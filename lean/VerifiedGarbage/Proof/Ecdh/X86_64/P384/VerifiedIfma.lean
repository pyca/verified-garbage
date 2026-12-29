module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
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
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.Comb
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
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
  invI _ := ⟨Or.inl rfl, @hII _ _ (by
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

theorem post_of_x {s s' : State} (h : EPost p384xi s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p384xi.C (dk p384xi s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p384xi.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

/-- The inversion of the table, for the odd windows' configuration. -/
theorem invSpecJO {c : Cfg} (hc : CfgOk c) (h6 : c.n = 6) (hi : c.inverse ≠ none)
    {base : Addr}
    (hb : ∀ w ∈ invJACallW c, (jwQO c).bits + 5 * (jwQO c).J ≤ w.1 ∨ w.1 + w.2 ≤ (jwQO c).bits) :
    Weierstrass.X86_64.InvSpecJ (jwQO c) c.C base wide (Impl.Ecdh.X86_64.Cfg.invJACall c) (invJACallW c) where
  ok := (invSpecJACall hc h6 hi).ok
  w := (invSpecJACall hc h6 hi (base := base)).w
  bits := hb

theorem p_ltO {c : Cfg} (hc : CfgOk c) : c.C.p < 2 ^ (64 * (jwQO c).M.n) := hc.p_lt

theorem oneO {c : Cfg} (hc : CfgOk c) :
    Weierstrass.toM c.C.p (2 ^ (64 * (jwQO c).M.n)) (jwQO c).one = 1 := by
  show Weierstrass.toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
  rw [toM_cmont hc]; rfl

/-- What the window method writes besides its slots, for `p384x`. -/
def eV (A : Impl.Fe48.X86_64.Vec) : List (Nat × Nat) :=
  (2240, 1296) :: (4096, 3840) :: (880, 96) :: (invJACallW p384x ++ Proof.Fe48.X86_64.P384.xz A)

/-! ## The six-base comb (`mulQC_ok`, `Comb.lean`) -/

/-- `ecdh_abi_of` for the contract with the comb's table of constants. -/
theorem ecdh_abi_ofC {code : Prog isa} {s : State}
    (h : WP isa code s fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ EPost p384xi s s')
    (hsp : ∀ i ∈ instrs code, Taint.clobbers i .rsp = false) (hfp : ∀ i ∈ instrs code, Taint.clobbers i .rbp = false)
    (hn : code.noCalls = true) (hm : code.allInstrs (fun i => !loadsMxcsr i) = true) (hs : ecdhX86_64C.pre s) :
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ ecdhX86_64C.post s s' := by
  obtain ⟨t, s', he, hsv, hpo⟩ := h
  have F := (Exec.regions he hn).2.2
  obtain ⟨-, hwr, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hm he
    ⟨fun r hr => ?_, ?_⟩, post_of_x hpo⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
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

/-- Constant time, on the code without its displacements, with the comb's table of constants at a public address
(`taintSym`). -/
theorem ecdh_ct_ifma : ConstantTime isa ecdhX86_64C.pre ecdhX86_64C.pub exchangeP384Ifma := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedIfma) (taintSym_eraseInv [Impl.Fe48.X86_64.P384EcdhWin.constsName])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

/-- `ecdh_ct_ifma` for the exchange with 512-bit products in the plane's doublings. -/
theorem ecdh_ct_zmm : ConstantTime isa ecdhX86_64C.pre ecdhX86_64C.pub exchangeP384Zmm := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedZmm) (taintSym_eraseInv [Impl.Fe48.X86_64.P384EcdhWin.constsName])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

/-- What the proof of `Verified` needs of the exchange's code: its calls are nested five deep (the exchange calls the
comb, whose chain calls its step, which calls the products' wrappers, which call the products), and inlined at every depth it is the code the
proofs run. -/
structure CombCodeG (mq : Prog isa) (code : Prog isa) : Prop where
  ok : code.InlineOkN 5 = true
  shOk : code.shareP384.InlineOkN 5 = true
  all : (code.joinCallsTo "vg_inv_ifma_pass").inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mq true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  ct : ConstantTime isa ecdhX86_64C.pre ecdhX86_64C.pub code
  park : exchangeParkM (code.joinCallsTo "vg_inv_ifma_pass").inlineAll = true
  tail : exchangeTailK (code.joinCallsTo "vg_inv_ifma_pass").inlineAll = true

/-- `CombCodeG` for the comb with the 256-bit doublings. -/
abbrev CombCode (code : Prog isa) : Prop := CombCodeG mulQC code

theorem ecdhS_checks_ifma : exchangeP384IfmaS.InlineOkNB 5 bSp = true := by lit_decide

theorem ecdhS_inlineOk_ifma : exchangeP384IfmaS.InlineOkN 5 = true := Code.inlineOkN_of_B ecdhS_checks_ifma

theorem combCode_ifma_checks : exchangeP384Ifma.InlineOkNB 5 (bMx + bFp) = true := by lit_decide

theorem combCode_ifma : CombCode exchangeP384Ifma where
  ok := Code.inlineOkN_of_B combCode_ifma_checks
  shOk := ecdhS_inlineOk_ifma
  all := by kernel_rfl
  mxcsr := Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB combCode_ifma_checks)
  fp := Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB combCode_ifma_checks)
  ct := ecdh_ct_ifma
  park := by lit_decide
  tail := by lit_decide

/-- The exchange with the multiplication `mq` computes the shared secret (`exchangeC_ok`). -/
def ExchangeOk (mq : Prog isa) : Prop :=
  ∀ {s₀ : State}, ecdhX86_64C.pre s₀ →
    exchangeParkM (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mq true).inline = true →
    exchangeTailK (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mq true).inline = true →
    WP isa (Impl.Ecdh.X86_64.Cfg.exchangeWith p384xi mq true).inline s₀ fun s' =>
      (∀ r ∈ (Cfg.saved).map Prod.fst, s'.gpr r = s₀.gpr r) ∧ EPost p384xi s₀ s'

theorem ecdh_verified_combG {mq code : Prog isa} (h : CombCodeG mq code) (hx : ExchangeOk mq) :
    Verified X86_64.target code.shareP384
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst
        (X86_64.abi.withConsts Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) 40) :=
  Verified.outlined h.ok h.shOk (Proof.P384.X86_64.Shared.same code) (by decide)
    (fun s hs => ecdh_abi_ofC
      (WP.same (SameRuns.of_joinCallsTo h.all) (hx hs (h.all ▸ h.park) (h.all ▸ h.tail)))
      (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies40C (fun _ h => Sig.clearN_of_pre_consts (d := 4) h) ecdh_patch40C
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1

theorem ecdh_verified_comb {code : Prog isa} (h : CombCode code) (hL : Weierstrass.Law Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hK : Weierstrass.KilledByN Spec.P384.curve) :
    Verified X86_64.target code.shareP384
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst
        (X86_64.abi.withConsts Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) 40) :=
  ecdh_verified_combG h fun hs hk hx => exchangeC_ok (p384xi_ok hI hII) hL hO hK hs hk hx

theorem ecdhS_checks_zmm : exchangeP384ZmmS.InlineOkNB 5 bSp = true := by lit_decide

theorem ecdhS_inlineOk_zmm : exchangeP384ZmmS.InlineOkN 5 = true := Code.inlineOkN_of_B ecdhS_checks_zmm

theorem combCode_zmm_checks : exchangeP384Zmm.InlineOkNB 5 (bMx + bFp) = true := by lit_decide

theorem combCode_zmm : CombCodeG mulQCZ exchangeP384Zmm where
  ok := Code.inlineOkN_of_B combCode_zmm_checks
  shOk := ecdhS_inlineOk_zmm
  all := by kernel_rfl
  mxcsr := Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB combCode_zmm_checks)
  fp := Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB combCode_zmm_checks)
  ct := ecdh_ct_zmm
  park := by lit_decide
  tail := by lit_decide

/-! ## Without secret residue -/

theorem exchangeIfma_codeSp : exchangeP384IfmaS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdhS_checks_ifma)

/-- `vg_ecdh_p384_ifma` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Ifma`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.body
      (Spec.Ecdh.P384.exchangeApi.contract (X86_64.abi.withConsts Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) 40) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384IfmaS
      stack := 40
      verified := ecdh_verified_comb combCode_ifma hL hI hII hO hK
      spSafe := exchangeIfma_codeSp } .evex
    (VG.Proof.EcKey.X86_64.Scrub.exchangeOut_consts _ _ Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts)

/-- `exchangeIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeIfma_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Ifma
      (Spec.Ecdh.P384.exchangeApi.contract (X86_64.abi.withConsts Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) (40 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP384IfmaS) (n := 40) (exchangeIfma_scrubbed.body hL hI hII hO hK)
    (VG.Proof.EcKey.X86_64.Scrub.exchangeOut_consts _ _ Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) (exchangeIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeIfma_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

theorem exchangeZmm_codeSp : exchangeP384ZmmS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdhS_checks_zmm)

/-- `vg_ecdh_p384_ifma_zmm` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Zmm`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeZmm_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Zmm.body
      (Spec.Ecdh.P384.exchangeApi.contract (X86_64.abi.withConsts Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) 40) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384ZmmS
      stack := 40
      verified := ecdh_verified_combG combCode_zmm fun hs hk hx => exchangeCZ_ok (p384xi_ok hI hII) hL hO hK hs hk hx
      spSafe := exchangeZmm_codeSp } .evex
    (VG.Proof.EcKey.X86_64.Scrub.exchangeOut_consts _ _ Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts)

/-- `exchangeZmm_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeZmm_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Zmm
      (Spec.Ecdh.P384.exchangeApi.contract (X86_64.abi.withConsts Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) (40 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP384ZmmS) (n := 40) (exchangeZmm_scrubbed.body hL hI hII hO hK)
    (VG.Proof.EcKey.X86_64.Scrub.exchangeOut_consts _ _ Impl.Fe48.X86_64.P384EcdhWin.ecdhConsts) (exchangeZmm_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeZmm_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP384Zmm.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Zmm
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP384Zmm.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeZmm_codeSp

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
    Proof.Fe48.X86_64.P384.VLay (jwQO p384xNoAdx) wide A where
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
  xzero := by cases A <;> decide +kernel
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
  zero := by cases A <;> decide +kernel
  bits := by cases A <;> decide +kernel
  it := by decide +kernel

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
  shOk : (code.shareP384 "vg_ecdh_p384_avx2").InlineOkN 3 = true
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

theorem ecdhS_checks_avx2 : exchangeP384Avx2NoAdxS.InlineOkNB 3 bSp = true := by lit_decide

theorem ecdhS_inlineOk_avx2 : exchangeP384Avx2NoAdxS.InlineOkN 3 = true := Code.inlineOkN_of_B ecdhS_checks_avx2

theorem vecCode_avx2_checks : exchangeP384Avx2NoAdx.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

theorem vecCode_avx2 : VecCode .avx2 exchangeP384Avx2NoAdx where
  ok := Code.inlineOkN_of_B vecCode_avx2_checks
  shOk := ecdhS_inlineOk_avx2
  all := by kernel_rfl
  mxcsr := Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB vecCode_avx2_checks)
  fp := Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB vecCode_avx2_checks)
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
    Verified X86_64.target (code.shareP384 "vg_ecdh_p384_avx2") (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P384.inst X86_64.abi 24) :=
  Verified.outlined h.ok h.shOk (Proof.P384.X86_64.Shared.same code "vg_ecdh_p384_avx2") (by decide)
    (fun s hs => ecdh_abi_of
      (WP.same (SameRuns.of_joinCallsTo h.all) (exchangeWithV_ok (p384xNoAdx_ok hI) hL (mulQP384Vec_ok hI hL hO hK) (mulQP384Vec_w hI) (pre_of_x hs) true (h.all ▸ h.park) (h.all ▸ h.tail)))
      (fun _ _ => post_of_x) (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies24 (fun _ h => Sig.clearN_of_pre (d := 2) h) ecdh_patch24
    fun _ _ _ _ h => Sig.rsp_of_pub h

theorem exchangeAvx2_codeSp : exchangeP384Avx2NoAdxS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdhS_checks_avx2)

/-- `vg_ecdh_p384_avx2` without ADX as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeAvx2_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx.body (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P384.exchangeApi)
    { code := exchangeP384Avx2NoAdxS
      stack := 24
      verified := ecdh_verified_vec vecCode_avx2 hL hI hO hK
      spSafe := exchangeAvx2_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchangeAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeAvx2_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P384.curve) (hK : Weierstrass.KilledByN Spec.P384.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP384Avx2NoAdx
      (Spec.Ecdh.P384.exchangeApi.contract X86_64.abi (24 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP384Avx2NoAdxS) (n := 24) (exchangeAvx2_scrubbed.body hL hI hO hK)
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
