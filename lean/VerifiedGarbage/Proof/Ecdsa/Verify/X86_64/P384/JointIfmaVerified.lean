module

public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointPublic
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointChecks
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.P384.X86_64.JointLayout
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
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA: `Verified`

The joint verifier with `jwindow` for its points meets the contract of `vg_ecdsa_p384_verify`, as the other
joint verifiers do (`JointVerified.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Impl.Ecdh.X86_64 (PX PY BP p384Ri)
open VG.Impl.Ecdsa.Verify.X86_64 (U V)
open VG.Impl.P384.X86_64 VG.Proof.P384.X86_64
open VG.Impl.Fe48.X86_64.P384 (jwindow)
open VG.Proof.Fe48.X86_64.P384 (JWLay JChecks JSt JPt JFin GTab Cv jwWr)
open VG.Proof.Ecdh.X86_64.P384 (eV)

/-- The points' code, with its calls inlined but those of the products. -/
abbrev points384IfmaI : Prog isa :=
  jwindow (jwQO p384x) publicJointAdxF (Impl.Ecdh.X86_64.Cfg.invJACall p384x)
    (2 * (2 ^ (64 * publicJointAdxF.K.M.n) * 2 ^ (64 * publicJointAdxF.K.M.n)) % Cv.p) p384Ri
    (p384vx.sl U) (p384vx.sl V) (Joint.window publicJointAdxF (jointDoubleAdx publicJointAdxF.K))

/-- `ModOkW` of one modulus is that of another with the same words and tests. -/
theorem modOkW_of {M M' : Mod} {size m : Nat} {mem : Mem} {base : Addr} (hn : M'.n = M.n) (ho : M'.mo = M.mo) (ht : M'.tmp = M.tmp)
    (hi : M'.minv = M.minv) (hr : ∀ m, M.ok m = true → M'.ok m = true) (h : ModOkW M size m mem base) : ModOkW M' size m mem base := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr m h7⟩ <;> simp only [hn, ho, ht, hi] <;> with_reducible assumption

/-- The working space. -/
theorem jw_lay (hI : InvSounds) : JWLay (jwQO p384x) publicJointAdxF size (p384vx.sl U) (p384vx.sl V) eV where
  vl := Ecdh.X86_64.P384.vLay hI
  jl := { n := rfl, g9 := rfl, sz := by decide, tbl := by decide, live := by decide +kernel, mo := by decide, bits := by decide +kernel }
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

theorem jw_frame : FrameLayout p384vx (jwWr (jwQO p384x) publicJointAdxF eV) := by
  constructor
  · unfold VG.Proof.Ecdsa.X86_64.FixedOk
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The taint checks of the loop in vectors and what is around it. -/
theorem jw_checks : JChecks (jwQO p384x) publicJointAdxF (Impl.Ecdh.X86_64.Cfg.invJACall p384x)
    (2 * (2 ^ (64 * publicJointAdxF.K.M.n) * 2 ^ (64 * publicJointAdxF.K.M.n)) % Cv.p) p384Ri where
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

/-- `2^-384` is the inverse of Montgomery's factor. -/
theorem ofNat_rinv {m R ri : Nat} [NeZero m] (hR : UnitMod m R) (h : ri * R % m = 1 % m) : Fin.ofNat m ri = rinv m R := by
  have e : Fin.ofNat m ri * Fin.ofNat m R = 1 := by
    rw [← ofNat_mul', ← ofNat_mod, h, ofNat_mod]; rfl
  have r := mul_rinv hR
  have : Fin.ofNat m ri * (Fin.ofNat m R * rinv m R) = rinv m R := by
    rw [← Lean.Grind.Semiring.mul_assoc, e, Lean.Grind.Semiring.one_mul]
  rwa [r, Lean.Grind.Semiring.mul_one] at this

theorem toM_mont_one {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP) :
    toM c.C.p (2 ^ (64 * j.K.M.n)) j.K.one = 1 := by
  rw [hK]
  show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
  simp only [Cfg.mont, Cfg.R, Nat.one_mul]
  exact toM_one (unitMod_pow_two hc.p_odd _)

theorem n_ltJ {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP) : c.C.n < 2 ^ (64 * j.K.M.n) := by
  rw [hK]; exact hc.n_lt

/-- `Q`, from the verifier's state. -/
theorem mid_pt {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hC : Law c.C) (hK : j.K = c.winCfg PX PY BP) {s₀ s : State} {base : Addr}
    {g : Reg → BitVec 64} (h : Mid c s₀ base g s) {Q : Point c.C} (hq : Rep c.C (tmv c.C c.n base s (c.sl PX))
      (tmv c.C c.n base s (c.sl PY)) (tmv c.C c.n base s (c.sl ONEP)) Q) : JPt j (tmv c.C j.K.M.n base s) Q :=
  ⟨by rw [hK]; exact hq, jointMid_point hc hC hK h hq, jointMid_affine hc hK h, jointMid_zero hK h⟩

/-- What `jwindow` leaves is what the rest of the verifier needs. -/
theorem jfin_post {c : Cfg} {j : Joint.Cfg} (hc : BaseCfgOk c) (hK : j.K = c.winCfg PX PY BP) {W : List (Nat × Nat)} (hF : FrameLayout c W)
    {s₀ s t : State} {g : Reg → BitVec 64} {Q : Point c.C} (h : Mid c s₀ (s₀.gpr .rcx) g s)
    (ht : JFin j (s₀.gpr .rcx) size (add (mul (sv c (s₀.gpr .rcx) s U) (G c.C)) (mul (sv c (s₀.gpr .rcx) s V) Q)) t)
    (hu : Unch (s₀.gpr .rcx) W s.mem t.mem) : JointPointsPost c s₀ s g Q t := by
  obtain ⟨st, rx, rz, pt⟩ := ht
  rw [hK] at rx rz pt
  refine ⟨⟨st, h.fixed.unch hc.n10 h.scr.nowrap hF.fixed hu,
    (sv_unch hu hc.n10 h.scr.nowrap (by decide) hF.k).trans h.k, ?_, rx, rz⟩, pt⟩
  refine (hu.word hF.flag ?_).trans h.flag
  have := sl_le c hc.n10 (i := FLAG) (by decide)
  have := hc.n0
  have := h.scr.nowrap
  omega_arith

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)

/-- The generator's table, from what the calling convention gives of it. -/
theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vx s₀) (h : Mid p384vx s₀ (s₀.gpr .rcx) g s) :
    GTab (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size s := by
  have hm : (p384GTab.tsym, p384vx.combWords p384GTab) ∈ p384vx.combConsts := gtab_mem_consts rfl
  have table := tbl_of_held_mem hm hp.tbls (by rw [hp.wr]; simp) (s := s)
    (fun r hr => by rw [h.rd, hp.rd]; simp [hr]) h.unch
  have len : (p384vx.combWords p384GTab).length = 3072 := by rw [p384vx_combWords]; exact p384GW_length
  rw [len] at table
  obtain ⟨⟨hrd, -⟩, hout⟩ := table
  rw [len] at hrd
  obtain ⟨r, hr, hc⟩ := hrd
  refine ⟨⟨r, hr, ?_⟩, fun d hd => ?_⟩
  · have := Region.contains_off hc (d := 0) (n := 24480) (by omega_using [])
    rw [show s₀.syms p384GTab.tsym + BitVec.ofNat 64 0 = s₀.syms p384GTab.tsym from BitVec.add_zero _] at this
    exact this
  · have := hout (d / 8) (by omega_using [hd]) (d % 8) (by omega_using [])
    rw [Offset.add_add, show 8 * (d / 8) + d % 8 = d by omega_using []] at this
    exact this

include hL

/-- What the points' code starts from. -/
theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vx s₀) (h : Mid p384vx s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p384vx publicJointAdxF p384GTab 1) (hc : BaseCfgOk p384vx) :
    JSt publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (p384vx.sl U) (p384vx.sl V) (sv p384vx (s₀.gpr .rcx) s U)
      (sv p384vx (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointAdxF.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨jointMid_field hc rfl (by decide +kernel) h, jointMid_generator hc hL hG rfl hp h, rfl, rfl, jw_gtab hp h⟩

include hT hI hO

/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points384_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vx s₀)
    (h : Mid p384vx s₀ (s₀.gpr .rcx) g s) {Q : Point p384vx.C} (hQ : onCurve p384vx.C Q = true)
    (hq : Rep p384vx.C (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PX))
      (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PY)) (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl ONEP)) Q) :
    WP isa points384IfmaI.inline s (JointPointsPost p384vx s₀ s g Q) := by
  have hcc := p384vx_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384vx publicJointAdxF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl
  have hm : UnitMod p384vx.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := p384Ri) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointAdxF.K.M.n)) (ri := p384Ri) (by decide +kernel)
  have hone : publicJointAdxF.K.one < p384vx.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384vx.C.p))
  have honeval : toM p384vx.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) publicJointAdxF.K.one = 1 := toM_mont_one hc rfl
  have nlt : p384vx.C.n < 2 ^ (64 * publicJointAdxF.K.M.n) := n_ltJ hc rfl
  have mp := mid_pt (j := publicJointAdxF) hc hL rfl h hq
  have st := jw_start hL hp h hG hc
  have iv := Ecdh.X86_64.P384.invSpecJO (p384x_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans h.u_lt nlt
  have vl := Nat.lt_trans h.v_lt nlt
  refine WP.mono (Fe48.X86_64.P384.jwindow_ok (jw_lay hI) Ecdh.X86_64.P384.vW joint_adx_add_layout joint_adx_init_layout joint_adx_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) (hcc.jdbl hL) (joint_adx_doubler hcc hL) hone honeval hc.onG hQ (fun _ => ⟨hO, by decide, hcc.am3⟩)
    ul vl mp iv st) fun t ⟨ft, ut⟩ => ?_
  exact jfin_post hc rfl jw_frame h ft ut

/-- `jwindow` leaks only the public verification inputs. -/
theorem points384_relCT {s₀ t₀ : State} (ps : VPre p384vx s₀) (pt : VPre p384vx t₀)
    (pub : JointPublic p384vx p384GTab s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p384vx s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p384vx t₀ (t₀.gpr .rcx) h t))
      points384IfmaI.inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p384vx_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384vx publicJointAdxF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl
  have hm : UnitMod p384vx.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := p384Ri) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointAdxF.K.M.n)) (ri := p384Ri) (by decide +kernel)
  have hone : publicJointAdxF.K.one < p384vx.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384vx.C.p))
  have honeval : toM p384vx.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) publicJointAdxF.K.one = 1 := toM_mont_one hc rfl
  have nlt : p384vx.C.n < 2 ^ (64 * publicJointAdxF.K.M.n) := n_ltJ hc rfl
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p384vx t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJointAdxF) hc rfl (by decide +kernel) pub hs ht'
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p384vx (s₀.mem (s₀.gpr .rdi) = 4) (keyX p384vx s₀) (keyY p384vx s₀)
  have hQ : onCurve p384vx.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p384vx.C (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PX))
      (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl PY))
      (tmv p384vx.C p384vx.n (s₀.gpr .rcx) s (p384vx.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p384vx (s₀.gpr .rcx) t U = sv p384vx (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p384vx (s₀.gpr .rcx) t V = sv p384vx (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJointAdxF p384vx.C (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generator hc hL hG rfl pt ht
  have tabT : GTab (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size t := by
    rw [base, pub.sym]
    exact jw_gtab pt ht
  have checks := joint_adx_mul_checks
  have mp := mid_pt (j := publicJointAdxF) hc hL rfl hs rep
  have iv := Ecdh.X86_64.P384.invSpecJO (p384x_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans hs.u_lt nlt
  have vl := Nat.lt_trans hs.v_lt nlt
  obtain ⟨trace, post⟩ := Fe48.X86_64.P384.jwindow_relCT (jw_lay hI) Ecdh.X86_64.P384.vW joint_adx_add_layout joint_adx_init_layout joint_adx_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) (hcc.jdbl hL) (joint_adx_doubler hcc hL) hone honeval hc.onG hQ (fun _ => ⟨hO, by decide, hcc.am3⟩)
    ul vl jw_checks checks.prepG checks.prepQ checks.cached checks.fixed checks.table checks.cache
    checks.seed checks.counter mp iv _ _ _ _ _ _
    ⟨js, ⟨fields.2, genT, u, v, tabT⟩⟩ es et
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

/-- The joint verifier with `jwindow` is constant time between runs from the same public inputs. -/
theorem jointVerify_p384_ifma_public_ct :
    ConstantTime isa (VPre p384vx) (JointPublic p384vx p384GTab) (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vx points384IfmaI).inline := by
  refine jointVerifyWith_ct_of_points (p384vx_ok hI) joint_adx_before_ct ?_ joint_adx_after_ct
  intro s₀ t₀ ps pt pub
  exact points384_relCT hL hT hI hO ps pt pub

/-- The joint verifier with `jwindow` meets the verifier's functional specification. -/
theorem jointVerify_p384_ifma_ok {s : State} (hp : VPre p384vx s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vx points384IfmaI).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p384vx s t := by
  refine jointVerifyWith_ok (p384vx_ok hI).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp ?_
  intro a g hM Q hQ hRep
  exact points384_ok hL hT hI hO hp hM hQ hRep

end

/-! ## `Verified` -/

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP384Ifma)

/-- `jointVerifyP384Ifma` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384IfmaErased : Prog isa := Code.erase jointVerifyP384Ifma

materialize_shared jointVerifyP384IfmaErased

theorem jointVerifyP384Ifma_inlineOk : jointVerifyP384Ifma.InlineOkN 4 = true :=
  Code.inlineOkN_of_erase (show jointVerifyP384IfmaErased.InlineOkN 4 = true by lit_decide)

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP384IfmaF : Prog isa := Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vx points384IfmaI

theorem jointVerifyP384Ifma_inlineAll : jointVerifyP384Ifma.inlineAll = jointVerifyP384IfmaF.inline := by kernel_rfl

theorem jointVerifyP384Ifma_rspMxcsr :
    jointVerifyP384Ifma.allInstrs (fun i => !Taint.clobbers i .rsp && !loadsMxcsr i) = true :=
  Code.rspMxcsr_of_erase (show jointVerifyP384IfmaErased.allInstrs _ = true by lit_decide)

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)
include hL hT hI hO

theorem jointVerify_x86_ifma (s : State) (hs : verifyX86_64.pre s) :
    ∃ t s', Exec isa jointVerifyP384Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' := by
  rw [jointVerifyP384Ifma_inlineAll]
  exact verify_abi_of_wp hs (jointVerify_p384_ifma_ok hL hT hI hO (pre_of_x hs))
    (by rw [← jointVerifyP384Ifma_inlineAll]; exact Code.allInstrs_inlineAll jointVerifyP384Ifma_rspMxcsr)
    (by rw [← jointVerifyP384Ifma_inlineAll]; exact Code.noCalls_inlineAll jointVerifyP384Ifma_inlineOk)

theorem jointVerify_ifma_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pub
      jointVerifyP384IfmaF.inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact jointVerify_p384_ifma_public_ct hL hT hI hO _ _ _ _ _ _
    (pre_of_x (implies.pre _ pre₁)) (pre_of_x (implies.pre _ pre₂))
    (show JointPublic p384vx p384GTab s₁ s₂ from { jointPublic_of_spec pub with }) e₁ e₂

theorem jointVerify_verified_ifma : Verified X86_64.target jointVerifyP384Ifma
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 32) :=
  Verified.of_inlineAll (k₀ := verifyK₀) jointVerifyP384Ifma_inlineOk (by decide)
    (fun s hs => jointVerify_x86_ifma hL hT hI hO s (implies.pre _ hs))
    (by rw [jointVerifyP384Ifma_inlineAll]; exact jointVerify_ifma_ct hL hT hI hO) implies32
    (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p384_verify_ifma`, taking the hash function's output: `jointVerify_verified_ifma`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384v.combConsts) 120) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (jointVerify_verified_ifma hL hT hI hO)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec32 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p384_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma
      stack := 120
      verified := verifyHash_verified_ifma hL hT hI hO
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)

omit hL hT hI hO in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

end

end VG.Proof.Ecdsa.Verify.X86_64.P384
