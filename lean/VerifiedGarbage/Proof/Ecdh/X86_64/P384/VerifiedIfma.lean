module

import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.Ecdh.P384
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitIfma
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacA
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Verified
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Contract
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Spec.Ecdh.P384

/-!
# ECDH over P-384 on x86-64 with AVX512_IFMA, and with AVX2: `Verified`

As `Verified.lean`, for `p384xi` (`p384` multiplying modulo `p` with BMI2 and
ADX) and code whose window method's loop is in vectors:
`mulQP384Vec_ok` is `mulQJE_with` (`WinJacOdd.lean`) with `vwindow_ok`
(`Proof/Fe48/X86_64/P384Win.lean`) for its window method, which also writes the
vectors' part of the working space and what its inversion does (`eV`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384

variable {A : Impl.Fe48.X86_64.Vec}

/-- `p384xi` is `p384x` but for `invIfma`. -/
theorem p384xi_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) : CfgOk p384xi where
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by
    rw [show p384xi.sh = 0 by unfold Cfg.sh; rw [show p384xi.C = p384.C from rfl]; exact p384_sh]; decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    Weierstrass.X86_64.InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384xi.C.n_ne_zero Proof.P384.n_prime, Weierstrass.X86_64.InvOk.ofMod (by decide +kernel) (by decide)⟩
  invI _ := .inl ⟨rfl, by decide +kernel, by decide +kernel, @hII _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    @hII _ p384xi.C.n_ne_zero Proof.P384.n_prime⟩
  window_am3 := fun _ => by unfold Weierstrass.AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold Weierstrass.AM3; decide +kernel
  am3 := by unfold Weierstrass.AM3; decide +kernel
  even _ := by decide

theorem pre_of_x {s : State} (h : ecdhX86_64.pre s) : EPre p384xi s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h10, h11⟩

theorem post_of_x {s s' : State} (h : EPost p384xi s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p384xi.C (dk p384xi s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p384xi.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

/-- The window method's working space for P-384 leaves the vectors' part (`VLay`). -/
theorem vLayI (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) :
    Proof.Fe48.X86_64.P384.VLay (jwQO p384xi) size A where
  lay := jwLayQO (p384xi_ok hI hII) (Or.inr rfl)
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
  wz := by cases A <;> decide
  xmo := by cases A <;> decide +kernel
  xro := by cases A <;> decide +kernel
  xbits := by cases A <;> decide +kernel
  xtbl := by cases A <;> decide +kernel
  xr := by cases A <;> decide +kernel

/-- The window method's working space for P-384 leaves the vectors' part (`VLay`), for `p384x`, whose
inversion ECDSA verification calls. -/
theorem vLay (hI : Weierstrass.X86_64.InvSounds) :
    Proof.Fe48.X86_64.P384.VLay (jwQO p384x) size A where
  lay := jwLayQO (p384x_ok hI) (Or.inr rfl)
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
  wz := by cases A <;> decide
  xmo := by cases A <;> decide +kernel
  xro := by cases A <;> decide +kernel
  xbits := by cases A <;> decide +kernel
  xtbl := by cases A <;> decide +kernel
  xr := by cases A <;> decide +kernel

/-- The inversion of the table, for the odd windows' configuration. -/
theorem invSpecJO {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hi : c.inverse ≠ none)
    {base : Addr}
    (hb : ∀ w ∈ invJACallW c, (jwQO c).bits + 5 * (jwQO c).J ≤ w.1 ∨ w.1 + w.2 ≤ (jwQO c).bits) :
    Weierstrass.X86_64.InvSpecJ (jwQO c) c.C base size (Impl.Ecdh.X86_64.Cfg.invJACall c) (invJACallW c) where
  ok := (invSpecJACall hc h6 hi).ok
  w := (invSpecJACall hc h6 hi (base := base)).w
  bits := hb

theorem p_ltO {c : Cfg} (hc : CfgOk c) : c.C.p < 2 ^ (64 * (jwQO c).M.n) := hc.p_lt

theorem oneO {c : Cfg} (hc : CfgOk c) :
    Weierstrass.toM c.C.p (2 ^ (64 * (jwQO c).M.n)) (jwQO c).one = 1 := by
  show Weierstrass.toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
  rw [toM_cmont hc]; rfl

/-- What the window method writes besides its slots. -/
def eVI (A : Impl.Fe48.X86_64.Vec) : List (Nat × Nat) :=
  (2240, 1296) :: (4096, 3840) :: (880, 96) :: (invJACallW p384xi ++ Proof.Fe48.X86_64.P384.xz A)

theorem vWI : Proof.Fe48.X86_64.P384.VW (jwQO p384xi) (eVI A) (invJACallW p384xi) A where
  v := ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))⟩
  t := List.mem_cons_of_mem _ List.mem_cons_self
  d := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  i := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  mo := by cases A <;> decide +kernel
  ro := by cases A <;> decide +kernel
  bits := by cases A <;> decide +kernel
  it := by decide +kernel

/-- What the window method writes besides its slots, for `p384x`. -/
def eV (A : Impl.Fe48.X86_64.Vec) : List (Nat × Nat) :=
  (2240, 1296) :: (4096, 3840) :: (880, 96) :: (invJACallW p384x ++ Proof.Fe48.X86_64.P384.xz A)

theorem vW : Proof.Fe48.X86_64.P384.VW (jwQO p384x) (eV A) (invJACallW p384x) A where
  v := ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))⟩
  t := List.mem_cons_of_mem _ List.mem_cons_self
  d := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  i := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  mo := by cases A <;> decide +kernel
  ro := by cases A <;> decide +kernel
  bits := by cases A <;> decide +kernel
  it := by decide +kernel

/-- The curve's constants as `vwindow_ok` states them. -/
theorem mulQP384Vec_eq : mulQP384Vec A (fun _ c => c) p384xi = .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384xi))
    (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384xi (2 * p384xi.C.n))
      (.seq (Impl.Fe48.X86_64.P384.vwindow (jwQO p384xi) (Impl.Ecdh.X86_64.Cfg.invJACall p384xi)
          (2 * (2 ^ (64 * (jwQO p384xi).M.n) * 2 ^ (64 * (jwQO p384xi).M.n)) % Proof.Fe48.X86_64.P384.Cv.p) Impl.Fe48.X86_64.P384.rInv A)
        (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384xi)))) := by cases A <;> kernel_rfl

theorem n_lt2 : 2 ^ (64 * p384xi.n) + 2 * p384xi.C.n ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ p384xi - 1) := by
  decide +kernel

/-- `mulQP384Vec` with its window inlined at every depth (its products call their tiles). -/
def mulQV (A : Impl.Fe48.X86_64.Vec) : Prog isa := .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384xi))
    (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384xi (2 * p384xi.C.n))
      (.seq (Impl.Fe48.X86_64.P384.vwindow (jwQO p384xi) (Impl.Ecdh.X86_64.Cfg.invJACall p384xi)
          (2 * (2 ^ (64 * (jwQO p384xi).M.n) * 2 ^ (64 * (jwQO p384xi).M.n)) % Proof.Fe48.X86_64.P384.Cv.p) Impl.Fe48.X86_64.P384.rInv A).inlineAll
        (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384xi))))

/-- The window method with its loop in vectors computes `[d]P` on P-384. -/
theorem mulQP384Vec_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOk p384xi (mulQV A) (mulQJW p384xi ++ eVI A) := by
  unfold mulQV
  refine mulQJE_with (p384xi_ok hI hII) (Or.inr rfl) hL hK (by decide) (m := 2) rfl n_lt2
    (by cases A <;> (unfold FixedOk; decide)) (by cases A <;> decide) fun hP k hkJ base s hs hM hF => ?_
  have h1 := vLayI (A := A) hI hII
  have h2 := Weierstrass.unitMod_pow_two (p384xi_ok hI hII).p_odd (64 * (jwQO p384xi).M.n)
  have h3 := p_ltO (p384xi_ok hI hII)
  have h4 := oneO (p384xi_ok hI hII)
  have h5 : (jwQO p384xi).one < Spec.P384.curve.p := Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (p384xi_ok hI hII).p_ge)
  have h6 := invSpecJO (p384xi_ok hI hII) rfl nofun (base := base) (by decide +kernel)
  have h7 := Proof.Fe48.X86_64.P384.toM_ri h2 (ri := Impl.Fe48.X86_64.P384.rInv) (by decide +kernel)
  rw [Proof.Fe48.X86_64.P384.inline_inlineAll]
  have hw := Proof.Fe48.X86_64.P384.vwindow_ok h1 vWI h2 hL (p384xi_ok hI hII).am3 hO (by decide +kernel) h3 h5 h4 (by decide +kernel) h7 hP hkJ h6 (by kernel_rfl) (by kernel_rfl) hs hM hF
  refine WP.mono hw fun s' ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun hk => e hk⟩

/-- What the multiplication writes keeps the constants, `d` and the flag (`MulW`). -/
theorem mulQP384Vec_w (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) : MulW p384xi (mulQJW p384xi ++ eVI A) where
  fixed := (mulQJ_w (p384xi_ok hI hII)).fixed.append (by cases A <;> (unfold FixedOk; decide))
  d := apart_append (mulQJ_w (p384xi_ok hI hII)).d (by cases A <;> decide)
  flag := apart_append (mulQJ_w (p384xi_ok hI hII)).flag (by cases A <;> decide)

/-- What the proof of `Verified` needs of an exchange's code: its calls are nested two deep (the parts of the window
method call the products), and inlined at every depth it is the code the proofs run. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (code : Prog isa) : Prop where
  ok : code.InlineOkN 2 = true
  all : (code.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi (mulQV A) true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  ct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub code
  park : exchangeParkM (code.joinCallsTo "vg_divsteps14").inlineAll = true
  tail : exchangeTailK (code.joinCallsTo "vg_divsteps14").inlineAll = true

/-- The base taint of the check: the arguments public, `out` and `scratch` the writable regions at `rdi` and
`rcx`, so that the IFMA inversion's pass count, a slot of the working space, stays public. -/
def ecdhTB : VG.X86_64.Taint.T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rcx, .rsp], flags := false, lens := [48, 8192],
    bases := [(.rdi, 0, 0), (.rcx, 1, 0)] }

theorem ecdhTB_agree {s₁ s₂ : State} (h₁ : ecdhX86_64.pre s₁) (h₂ : ecdhX86_64.pre s₂)
    (hp : ecdhX86_64.pub s₁ s₂) : VG.X86_64.Taint.Agree ecdhTB s₁ s₂ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  have wf : ∀ {s : State}, ecdhX86_64.pre s → Taint.Wf ecdhTB s := fun hs => by
    obtain ⟨-, hw, hd, -⟩ := hs
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun p hp => ?_⟩
    · rw [hw]; exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
    · rw [hw]; exact List.pairwise_pair.mpr hd
    · rw [hw]; intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · show 48 ≤ 2 ^ 64; decide
      · show 8192 ≤ 2 ^ 64; decide
    · simp only [ecdhTB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Taint.region, hw, List.getD_cons_succ, List.getD_cons_zero, BitVec.add_zero]
  refine ⟨⟨fun r hr => ?_, fun hf => (by cases hf)⟩, fun _ => ?_, wf h₁, wf h₂, fun _ h => (by cases h),
    fun _ h => (by cases h), Taint.noLo, Taint.noXr, Taint.noKr⟩
  · have hr' := RegSet.mem_ofList.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h0
  · rw [h₁.2.1, h₂.2.1, h1, h4]

/-- Constant time, with the writable regions in the taint (`ecdhTB`), on the code with its
displacements. -/
theorem ecdh_ct_ifma : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP384Ifma :=
  VG.Taint.constantTime (A := taintS) ecdhTB (fun _ _ h₁ h₂ hp => ecdhTB_agree h₁ h₂ hp) (by taint_decide)

theorem vecCode_ifma : VecCode .ifma exchangeP384Ifma where
  ok := by lit_decide
  all := by kernel_rfl
  mxcsr := by lit_decide
  fp := by lit_decide
  ct := ecdh_ct_ifma
  park := by lit_decide
  tail := by lit_decide

theorem implies16 :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16) :=
  implies.stack_abi (by
    sig_implies_sat [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch16 (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16).pre s)
    (hp : ecdhX86_64.post s b) : ecdhX86_64.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 48)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem ecdh_verified_vec {code : Prog isa} (h : VecCode A code) (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    Verified X86_64.target code (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 16) :=
  Verified.of_inlineAll_ct h.ok (by decide)
    (fun s hs => ecdh_abi_of
      (WP.same (SameRuns.of_joinCallsTo h.all) (exchangeWithV_ok (p384xi_ok hI hII) hL (mulQP384Vec_ok hI hII hL hO hK) (mulQP384Vec_w hI hII) (pre_of_x hs) true (h.all ▸ h.park) (h.all ▸ h.tail)))
      (fun _ _ => post_of_x) (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies16 (fun _ h => Sig.clearN_of_pre (d := 1) h) ecdh_patch16

/-! ## Without secret residue -/

theorem exchangeIfma_codeSp : exchangeP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p384_ifma` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Ifma`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.body (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384Ifma
      stack := 16
      verified := ecdh_verified_vec vecCode_ifma hL hI hII hO hK
      spSafe := exchangeIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchangeIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeIfma_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Ifma
      (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi (16 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP384Ifma) (n := 16) (exchangeIfma_scrubbed.body hL hI hII hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)) (exchangeIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeIfma_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

/-! ## Without BMI2 and ADX in the scalar products (`p384xNoAdx`)

The proofs above, for `p384xNoAdx`: the same code but for its scalar products. -/

namespace NoAdx

open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64

/-- `p384xNoAdx` is `p384x` but for `adx`. -/
theorem p384xNoAdx_ok (hI : InvSounds) : CfgOk p384xNoAdx where
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask h := absurd h (by decide)
  sh := by
    rw [show p384xNoAdx.sh = 0 by unfold Cfg.sh; rw [show p384xNoAdx.C = p384.C from rfl]; exact p384_sh]; decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, @hI _ _ Proof.P384.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384xNoAdx.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem pre_of_x {s : State} (h : ecdhX86_64.pre s) : EPre p384xNoAdx s := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h6, h7, h10, h11⟩

theorem post_of_x {s s' : State} (h : EPost p384xNoAdx s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p384xNoAdx.C (dk p384xNoAdx s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p384xNoAdx.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

/-- The window method's working space for P-384 leaves the vectors' part (`VLay`). -/
theorem vLay (hI : Weierstrass.X86_64.InvSounds) :
    Proof.Fe48.X86_64.P384.VLay (jwQO p384xNoAdx) size A where
  lay := jwLayQO (p384xNoAdx_ok hI) (Or.inr rfl)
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
  wz := by cases A <;> decide
  xmo := by cases A <;> decide +kernel
  xro := by cases A <;> decide +kernel
  xbits := by cases A <;> decide +kernel
  xtbl := by cases A <;> decide +kernel
  xr := by cases A <;> decide +kernel

/-- What the window method writes besides its slots. -/
def eV (A : Impl.Fe48.X86_64.Vec) : List (Nat × Nat) :=
  (2240, 1296) :: (4096, 3840) :: (880, 96) :: (invJACallW p384xNoAdx ++ Proof.Fe48.X86_64.P384.xz A)

theorem vW : Proof.Fe48.X86_64.P384.VW (jwQO p384xNoAdx) (eV A) (invJACallW p384xNoAdx) A where
  v := ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))⟩
  t := List.mem_cons_of_mem _ List.mem_cons_self
  d := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  i := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  mo := by cases A <;> decide +kernel
  ro := by cases A <;> decide +kernel
  bits := by cases A <;> decide +kernel
  it := by decide +kernel

/-- The curve's constants as `vwindow_ok` states them. -/
theorem mulQP384Vec_eq : mulQP384Vec A (fun _ c => c) p384xNoAdx = .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384xNoAdx))
    (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384xNoAdx (2 * p384xNoAdx.C.n))
      (.seq (Impl.Fe48.X86_64.P384.vwindow (jwQO p384xNoAdx) (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx)
          (2 * (2 ^ (64 * (jwQO p384xNoAdx).M.n) * 2 ^ (64 * (jwQO p384xNoAdx).M.n)) % Proof.Fe48.X86_64.P384.Cv.p) Impl.Fe48.X86_64.P384.rInv A)
        (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384xNoAdx)))) := by cases A <;> kernel_rfl

theorem n_lt2 : 2 ^ (64 * p384xNoAdx.n) + 2 * p384xNoAdx.C.n ≤ 2 * 32 ^ (Impl.Ecdh.X86_64.Cfg.jwinJ p384xNoAdx - 1) := by
  decide +kernel

/-- `mulQP384Vec` with its window inlined at every depth (its products call their tiles). -/
def mulQV (A : Impl.Fe48.X86_64.Vec) : Prog isa := .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p384xNoAdx))
    (.seq (Impl.Ecdh.X86_64.Cfg.jwinPrepO p384xNoAdx (2 * p384xNoAdx.C.n))
      (.seq (Impl.Fe48.X86_64.P384.vwindow (jwQO p384xNoAdx) (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx)
          (2 * (2 ^ (64 * (jwQO p384xNoAdx).M.n) * 2 ^ (64 * (jwQO p384xNoAdx).M.n)) % Proof.Fe48.X86_64.P384.Cv.p) Impl.Fe48.X86_64.P384.rInv A).inlineAll
        (.block (Impl.Ecdh.X86_64.Cfg.fixSign p384xNoAdx))))

/-- The window method with its loop in vectors computes `[d]P` on P-384. -/
theorem mulQP384Vec_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Weierstrass.Law Spec.P384.curve)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    MulOk p384xNoAdx (mulQV A) (mulQJW p384xNoAdx ++ eV A) := by
  unfold mulQV
  refine mulQJE_with (p384xNoAdx_ok hI) (Or.inr rfl) hL hK (by decide) (m := 2) rfl n_lt2
    (by cases A <;> (unfold FixedOk; decide)) (by cases A <;> decide) fun hP k hkJ base s hs hM hF => ?_
  have h1 := vLay (A := A) hI
  have h2 := Weierstrass.unitMod_pow_two (p384xNoAdx_ok hI).p_odd (64 * (jwQO p384xNoAdx).M.n)
  have h3 := p_ltO (p384xNoAdx_ok hI)
  have h4 := oneO (p384xNoAdx_ok hI)
  have h5 : (jwQO p384xNoAdx).one < Spec.P384.curve.p := Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (p384xNoAdx_ok hI).p_ge)
  have h6 := invSpecJO (p384xNoAdx_ok hI) rfl nofun (base := base) (by decide +kernel)
  have h7 := Proof.Fe48.X86_64.P384.toM_ri h2 (ri := Impl.Fe48.X86_64.P384.rInv) (by decide +kernel)
  rw [Proof.Fe48.X86_64.P384.inline_inlineAll]
  have hw := Proof.Fe48.X86_64.P384.vwindow_ok h1 vW h2 hL (p384xNoAdx_ok hI).am3 hO (by decide +kernel) h3 h5 h4 (by decide +kernel) h7 hP hkJ h6 (by kernel_rfl) (by kernel_rfl) hs hM hF
  refine WP.mono hw fun s' ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun hk => e hk⟩

/-- What the multiplication writes keeps the constants, `d` and the flag (`MulW`). -/
theorem mulQP384Vec_w (hI : Weierstrass.X86_64.InvSounds) : MulW p384xNoAdx (mulQJW p384xNoAdx ++ eV A) where
  fixed := (mulQJ_w (p384xNoAdx_ok hI)).fixed.append (by cases A <;> (unfold FixedOk; decide))
  d := apart_append (mulQJ_w (p384xNoAdx_ok hI)).d (by cases A <;> decide)
  flag := apart_append (mulQJ_w (p384xNoAdx_ok hI)).flag (by cases A <;> decide)

/-- What the proof of `Verified` needs of an exchange's code: its calls are nested three deep (the parts of the window
method call the products, which call their tiles), and inlined at every depth it is the code the proofs run. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (code : Prog isa) : Prop where
  ok : code.InlineOkN 3 = true
  all : (code.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xNoAdx (mulQV A) true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  ct : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub code
  park : exchangeParkM (code.joinCallsTo "vg_divsteps14").inlineAll = true
  tail : exchangeTailK (code.joinCallsTo "vg_divsteps14").inlineAll = true

theorem ecdh_ct_avx2 : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP384Avx2NoAdx := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedAvx2NoAdx) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h0

theorem vecCode_avx2 : VecCode .avx2 exchangeP384Avx2NoAdx where
  ok := by lit_decide
  all := by kernel_rfl
  mxcsr := by lit_decide
  fp := by lit_decide
  ct := ecdh_ct_avx2
  park := by lit_decide
  tail := by lit_decide

theorem implies24 :
    ecdhX86_64.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 24) :=
  implies.stack_abi (by
    sig_implies_sat [Spec.EcKey.P384.inst, Spec.Ecdh.Instance.exchangeContract,
      Spec.Ecdh.Instance.exchangeSig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
      X86_64.argRegs, satState] [satState] using satState)

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch24 (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 24).pre s)
    (hp : ecdhX86_64.post s b) : ecdhX86_64.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies24.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 2) hs) (p := s.gpr .rdi) (n := 48)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem ecdh_verified_vec {code : Prog isa} (h : VecCode A code) (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    Verified X86_64.target code (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 24) :=
  Verified.of_inlineAll_ct h.ok (by decide)
    (fun s hs => ecdh_abi_of
      (WP.same (SameRuns.of_joinCallsTo h.all) (exchangeWithV_ok (p384xNoAdx_ok hI) hL (mulQP384Vec_ok hI hL hO hK) (mulQP384Vec_w hI) (pre_of_x hs) true (h.all ▸ h.park) (h.all ▸ h.tail)))
      (fun _ _ => post_of_x) (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies24 (fun _ h => Sig.clearN_of_pre (d := 2) h) ecdh_patch24

theorem exchangeAvx2_codeSp : exchangeP384Avx2NoAdx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p384_avx2` without ADX as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeAvx2_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx.body (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384Avx2NoAdx
      stack := 24
      verified := ecdh_verified_vec vecCode_avx2 hL hI hO hK
      spSafe := exchangeAvx2_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchangeAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeAvx2_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx
      (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi (24 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP384Avx2NoAdx) (n := 24) (exchangeAvx2_scrubbed.body hL hI hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)) (exchangeAvx2_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeAvx2_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeAvx2_codeSp

end NoAdx

end VG.Proof.Ecdh.X86_64.P384
