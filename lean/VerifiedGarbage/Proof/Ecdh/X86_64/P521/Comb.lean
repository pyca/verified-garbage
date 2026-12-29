module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.ContractC
public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Win
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOddG
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdh.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P521.ContractC
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Spec.Ecdh.P521

-- separate module: the comb's link to the exchange imports the comb window's proof, whose Mathlib instances the
-- exchange's other proofs must not see

/-! # P-521 key exchange with AVX512_IFMA, by the six-base comb

The multiplication masks and makes the scalar odd, runs the comb (`combWin_ok`), which reads the static table of
constants (`VG_P521_ECDH_IFMA`, `ConstsG`), and fixes the sign: `mulQC_ok` is `MulOkG` for it. -/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p


open VG.Impl.Fe48.X86_64.P521C6 (constsName constsWords ecdhConsts)
open VG.Proof.Fe48.X86_64.P521C6 (ConstsAt zW RepR)

/-- The static table of the comb's constants: readable, its words, and past the 16 KiB working space. -/
def ConstsG (base : Addr) (s : State) : Prop :=
  InRegions s.rd (s.syms constsName) (8 * constsWords.length) ∧
  (∀ i < constsWords.length, s.mem.readW (s.syms constsName + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms constsName).toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  Region.Disjoint ⟨s.syms constsName, 8 * constsWords.length⟩ ⟨base, 16384⟩

private theorem ConstsG.at {base : Addr} {s : State} (h : ConstsG base s) : ConstsAt base (s.syms constsName) s := by
  obtain ⟨⟨r, hr, hc⟩, hv, hn, hf⟩ := h
  exact ⟨rfl, ⟨⟨r, List.mem_append_left _ hr, hc⟩, hv⟩, hn, hf⟩

/-- The table's bytes are past the working space. -/
theorem consts_out {base T : Addr} (hn : T.toNat + 8 * constsWords.length ≤ 2 ^ 64)
    (hf : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 16384⟩) :
    ∀ i < constsWords.length, ∀ b < 8, 8192 ≤ Mont.ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  intro i hi b hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := hf _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

theorem ConstsG.keep {base : Addr} {s s' : State} (h : ConstsG base s) (hy : s'.syms = s.syms) (hrd : s'.rd = s.rd)
    (hb : Beyond base wide s.mem s'.mem) : ConstsG base s' := by
  obtain ⟨hr, hv, hn, hf⟩ := h
  refine ⟨by rw [hrd, hy]; exact hr, fun i hi => ?_, by rw [hy]; exact hn, by rw [hy]; exact hf⟩
  rw [hy, ← hv i hi]
  exact Mem.readW_congr fun b hb' => hb _ (consts_out hn hf i hi b (by omega_using [hb']))

/-- The multiplication with the comb inlined at every depth. -/
def mulQC : Prog isa := .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p521xi ++ oddScalar 9 p521xi.C.n (p521xi.sl K) Impl.Fe48.X86_64.P521.S1))
  (.seq (Impl.Fe48.X86_64.P521C6.combWin p521xi.MP').inlineAll (.block (Impl.Ecdh.X86_64.Cfg.fixSign p521xi)))

/-- What the multiplication with the comb writes, before the power: `R`, `T0` to `T2`, `T4` to `K`, the slots past
`D` to `RR`, and everything past the table of `k`'s bits. -/
def cWP : List (Nat × Nat) := [(1072, 288), (1704, 288), (1992, 144), (2224, 144), (2440, 272), (3328, 13056)]

/-- What the multiplication with the comb and the power write. -/
private def cW : List (Nat × Nat) := cWP ++ pwW p521xi

private theorem mulQC_w : MulW p521xi cW := ⟨by unfold FixedOk; decide, by decide, by decide⟩

private theorem point_inl : (Impl.Fe48.X86_64.P521.point p521xi.MP').inlineAll = (Impl.Fe48.X86_64.P521.point p521xi.MP').inline := by
  kernel_rfl

private theorem toW_inl : (Impl.Fe48.X86_64.P521.toW p521xi.MP').inlineAll = (Impl.Fe48.X86_64.P521.toW p521xi.MP').inline := by
  kernel_rfl

/-- The multiplication with the comb, before the power: `[k]P` at `R` in projective coordinates, for a caller other
than the exchange (verification) as for the exchange. -/
theorem mulQCP_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hL : Law Spec.P521.curve)
    (hO : PrimeOrder Spec.P521.curve) (hK : KilledByN Spec.P521.curve) {base : Addr} {s : State}
    (hs : Scr s base wide) (hZ : Scr s base 16384) (hG : ConstsG base s) {g : Reg → BitVec 64}
    (F : Fixed p521xi base g s.mem) {P : Point p521xi.C} (hP : onCurve p521xi.C P = true)
    (hpx : sv p521xi base s PX < p521xi.C.p) (hpy : sv p521xi base s PY < p521xi.C.p)
    (hrep : Rep p521xi.C (tmv p521xi.C p521xi.n base s (p521xi.sl PX)) (tmv p521xi.C p521xi.n base s (p521xi.sl PY))
      (tmv p521xi.C p521xi.n base s (p521xi.sl ONEP)) P)
    {k : Nat} (hk : sv p521xi base s K = k) (hk8 : k < 2 ^ (8 * p521xi.C.len))
    (ht₀ : s.mem (off base (bitsAt p521xi.n 0)) = if k.testBit 0 then 1 else 0) :
    WP isa mulQC.inline s (MulPostP p521xi cWP base g P k s) := by
  have hc := (p521xi_ok hI hII).toBaseCfgOk
  have h7 : p521xi.n < 10 := by decide
  have e0 : mulQC.inline = .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p521xi ++ oddScalar 9 p521xi.C.n (p521xi.sl K) Impl.Fe48.X86_64.P521.S1))
      (.seq (Impl.Fe48.X86_64.P521C6.combWin p521xi.MP').inlineAll (.block (Impl.Ecdh.X86_64.Cfg.fixSign p521xi))) := by
    show Code.seq _ (Code.seq (Code.inline (Code.inlineAll _)) _) = _
    rw [Proof.Fe48.X86_64.P384.inline_inlineAll]
    rfl
  rw [e0]
  refine WP.seq (WP.mono_syms (odd_ok hI hII hs hk hk8) fun a ⟨sa, ka, Ua, ea⟩ ya => ?_)
  have Fa := F.unch h7 hs.nowrap (by unfold FixedOk; decide) Ua
  have h10 : (1 : Fe Cv) ≠ 0 := by decide +kernel
  have ez : tmv Cv p521xi.n base s (p521xi.sl ONEP) = 1 := tm_one hc.p_odd F.onep
  obtain ⟨hj, hP0⟩ := of_one (C := Cv) hrep ez h10
  have ex : wordsVal a.mem base 2800 9 = wordsVal s.mem base 2800 9 := Ua.wordsVal (by decide) (by decide)
  have ey : wordsVal a.mem base 3160 9 = wordsVal s.mem base 3160 9 := Ua.wordsVal (by decide) (by decide)
  have hj' : InvJ Cv (tm base a.mem 2800) (tm base a.mem 3160) 1 P := by
    rw [tm_eq ex, tm_eq ey, ← tm9 (s := s) n9, ← tm9 (s := s) n9]; exact hj
  have za : Scr a base 16384 := ⟨sa.rdi, by rw [ka.wr]; exact hZ.wr, hZ.nowrap⟩
  have hCa : ConstsAt base (s.syms constsName) a := by
    rw [← ya]; exact (hG.keep ya ka.rd (Unch.beyond Ua (by decide))).at
  refine WP.seq (WP.mono (VG.Proof.Fe48.X86_64.P521C6.combWin_ok mp point_inl toW_inl hL hO (p521xi_ok hI hII).am3 hP hP0
    za sa hCa (modPW_of hc Fa.mp) (by rw [ex]; exact hpx) (by rw [ey]; exact hpy) hj' rfl) fun b ⟨kb, Ub, _, lb, rb⟩ => ?_)
  have Fb := Fa.unch h7 hs.nowrap (by unfold FixedOk; decide) Ub
  have sb : Scr b base 8192 := sa.of_keepRegs kb (by decide)
  have tb : b.mem (off base 3304) = if k.testBit 0 then 1 else 0 :=
    ((Ub.byte (by decide) (by decide)).trans (Ua.byte (by decide) (by decide))).trans ht₀
  refine WP.mono (fix_ok hI hII sb Fb (lb _ (by simp)) tb) fun c ⟨sc, kc, Uc, ec⟩ => ?_
  have Fc := Fb.unch h7 hs.nowrap (by unfold FixedOk; decide) Uc
  have zc : wordsVal c.mem base 1216 9 = wordsVal b.mem base 1216 9 := Uc.wordsVal (by decide) (by decide)
  have xc : wordsVal c.mem base 1072 9 = wordsVal b.mem base 1072 9 := Uc.wordsVal (by decide) (by decide)
  have hyl : wordsVal b.mem base 1144 9 < p := lb 1144 (by simp)
  refine ⟨(((ka.mono (by decide)).trans kb).trans (kc.mono (by decide)) : KeepRegs (invClob 9) s c).mono (by decide), sc, Fc, ((Ua.trans Ub).trans Uc).cover (by decide),
    fun h1 hn => ?_, ?_, ?_, ?_⟩
  · have e := ea hn
    have q := rb (by rw [e]; exact ⟨OddWin.oddK_odd (by decide +kernel) (Nat.le_of_lt hn), (OddWin.oddK_lt h1 hn).2⟩)
    unfold RepR at q
    rw [e] at q
    simp only [zmul, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at q
    rw [← tm9 (s := b) n9, ← tm9 (s := b) n9, ← tm9 (s := b) n9] at q
    exact rep_fix hL hK hP xc zc ec hyl h1 hn q
  · exact lt_of_eq_of_lt xc (lb 1072 (by simp))
  · show wordsVal c.mem base 1144 9 < p
    rw [ec]
    split
    · exact hyl
    · exact Nat.mod_lt _ (by decide +kernel)
  · exact lt_of_eq_of_lt zc (lb _ (by simp))

/-- The comb computes `[d]P` on P-521, reading the static table of its constants. -/
private theorem mulQC_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hL : Law Spec.P521.curve)
    (hO : PrimeOrder Spec.P521.curve) (hK : KilledByN Spec.P521.curve) : MulOkG p521xi mulQC cW [16384] ConstsG := by
  intro base s hs hZ hG g F _ P hP hpx hpy hrep _ _ _ k hk hk8 ht₀ rest R h
  have hc := (p521xi_ok hI hII).toBaseCfgOk
  refine WP.seq (WP.mono (mulQCP_ok hI hII hL hO hK hs (hZ _ (List.mem_singleton_self _)) hG F hP hpx hpy hrep hk hk8
    (ht₀ 0 (by decide))) fun c H => ?_)
  refine WP.seq (WP.mono (pPow_ok hc H.scr (modP_of hc H.fixed.mp) H.rz_lt) fun d ⟨kd, Ud, ld, vd⟩ => h d ?_)
  have xd : wordsVal d.mem base (p521xi.sl RX) p521xi.n = wordsVal c.mem base (p521xi.sl RX) p521xi.n :=
    Ud.wordsVal (by decide) (by decide)
  have yd : wordsVal d.mem base (p521xi.sl RY) p521xi.n = wordsVal c.mem base (p521xi.sl RY) p521xi.n :=
    Ud.wordsVal (by decide) (by decide)
  have zd : wordsVal d.mem base (p521xi.sl RZ) p521xi.n = wordsVal c.mem base (p521xi.sl RZ) p521xi.n :=
    Ud.wordsVal (by decide) (by decide)
  refine ⟨H.scr.of_keepRegs kd (by decide), by rw [kd.rd, H.keep.rd], by rw [kd.wr, H.keep.wr],
    (H.unch.trans Ud).cover (by decide), fun h1 hn => ?_, ld, ?_, ?_⟩
  · rw [tmv9 xd, tmv9 yd, tmv9 zd]
    exact H.q h1 hn
  · exact pow_tm zd vd
  · exact lt_of_eq_of_lt zd H.rz_lt

theorem pre_of_xC {s : State} (h : ecdhX86_64WC.pre s) :
    EPreR p521xi [16384] [⟨s.syms constsName, 8 * constsWords.length⟩] (nw s) := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11, -⟩ := h
  have hs : Region.Sub ⟨s.gpr .rcx, 8192⟩ ⟨s.gpr .rcx, 16384⟩ := Region.sub_prefix (by decide)
  exact ⟨h1, rfl, h3.sub_right hs, h6.sub_right hs, h7.sub_right hs, h10,
    show (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64 by omega,
    fun z hz => by rw [List.mem_singleton.mp hz]; exact h11⟩

theorem consts_start {s : State} (h : ecdhX86_64WC.pre s) : ConstsG (s.gpr .rcx) (nw s) := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, hv, hn, hd⟩ := h
  refine ⟨⟨⟨s.syms constsName, 8 * constsWords.length⟩, ?_, Region.contains_self _ _⟩, hv, hn, hd _ (by simp)⟩
  show _ ∈ s.rd
  rw [h1]; simp

/-- The exchange's code, run from `vg_ecdh_p521_ifma`'s state, meets the contract if it meets the proof's
postcondition from the state with the working space as 8 KiB and 16 KiB (`nw`). -/
theorem ecdh_abi_ofWC {code : Prog isa} {s : State}
    (h : WP isa code (nw s) fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = (nw s).gpr r) ∧ EPost p521xi (nw s) s')
    (hsp : ∀ i ∈ instrs code, Taint.clobbers i .rsp = false) (hfp : ∀ i ∈ instrs code, Taint.clobbers i .rbp = false)
    (hn : code.noCalls = true) (hm : code.allInstrs (fun i => !loadsMxcsr i) = true) (hs : ecdhX86_64WC.pre s) :
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ ecdhX86_64WC.post s s' := by
  obtain ⟨-, hwr, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  have hc : Covers [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩] s.wr := by
    rw [hwr]
    refine Covers.cons (Covers.of_mem (by simp)) (Covers.cons ?_ (Covers.of_mem (by simp)))
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨⟨s.gpr .rcx, 16384⟩, by simp, 0, by simp, show 0 + 8192 ≤ 16384 by decide⟩
  obtain ⟨t, s', he, hsv, hpo⟩ := regionModel.wp_narrow (s := s) (r := s.rd)
    (w := [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩])
    (Q := fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ EPost p521xi s s') h
    ((Covers.refl _).append hc) hc (Code.noFrames_of_noCalls hn) (.inl hn) fun _ _ _ _ _ _ hp => hp
  have F := (Exec.regions he hn).2.2
  refine ⟨t, s', he, abiPreserved_of_exec hm he ⟨fun r hr => ?_, ?_⟩, post_of_x hpo⟩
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
theorem ecdh_ct_ifma : ConstantTime isa ecdhX86_64WC.pre ecdhX86_64WC.pub exchangeP521Ifma := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedIfma) (taintSym_eraseInv [constsName])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

/-- What the proof of `Verified` needs of the exchange's code: its calls are nested three deep (the exchange calls the
comb, which calls the products and the plane doubling, which call the carries), and inlined at every depth it is the
code the proofs run. -/
structure CombCode (code : Prog isa) : Prop where
  ok : code.InlineOkN 3 = true
  shOk : code.shareP521.InlineOkN 3 = true
  all : (code.joinCallsTo "vg_inv_ifma_pass").inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p521xi mulQC true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  ct : ConstantTime isa ecdhX86_64WC.pre ecdhX86_64WC.pub code
  keep : exchangeParkM (code.joinCallsTo "vg_inv_ifma_pass").inlineAll = true ∧
    exchangeTailK (code.joinCallsTo "vg_inv_ifma_pass").inlineAll = true

theorem ecdhS_checks_ifma : exchangeP521IfmaS.InlineOkNB 3 bSp = true := by lit_decide

theorem ecdhS_inlineOk_ifma : exchangeP521IfmaS.InlineOkN 3 = true := Code.inlineOkN_of_B ecdhS_checks_ifma

theorem combCode_ifma_checks : exchangeP521Ifma.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

theorem combCode_ifma : CombCode exchangeP521Ifma where
  ok := Code.inlineOkN_of_B combCode_ifma_checks
  shOk := ecdhS_inlineOk_ifma
  all := by kernel_rfl
  mxcsr := Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB combCode_ifma_checks)
  fp := Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB combCode_ifma_checks)
  ct := ecdh_ct_ifma
  keep := by lit_decide

theorem ecdh_verified_comb {code : Prog isa} (h : CombCode code) (hL : Weierstrass.Law Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified X86_64.target code.shareP521 (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst
      (X86_64.abi.withConsts ecdhConsts) 24 Spec.Ecdh.P521.wideScratchWords) :=
  Verified.outlined h.ok h.shOk (Proof.P521.X86_64.Shared.same code) (by decide)
    (fun s hs => ecdh_abi_ofWC
      (WP.same (SameRuns.of_joinCallsTo h.all) (exchangeWithKG_ok (p521xi_ok hI hII).toBaseCfgOk hL (mulQC_ok hI hII hL hO hK)
        mulQC_w (pre_of_xC hs) (fun _ hy hrd hb => (consts_start hs).keep hy hrd hb) true
        (KeepsLow.of_park (by decide) (by have k := h.all ▸ h.keep.1; rw [exchangeWith_inline, exchangeParkM_seq] at k; exact k)) (h.all ▸ h.keep.2)))
      (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies24C (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) ecdh_patch24C
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1



/-! ## Without secret residue -/

theorem exchangeIfma_codeSp : exchangeP521IfmaS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB ecdhS_checks_ifma)

theorem exchangeIfma_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP521Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP521Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP521Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

/-- `vg_ecdh_p521_ifma` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP521Ifma`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP521Ifma.body
      ((Spec.Ecdh.P521.exchangeApi Spec.Ecdh.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.Fe48.X86_64.P521C6.ecdhConsts) 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi Spec.Ecdh.P521.wideScratchWords)
    { code := exchangeP521IfmaS
      stack := 24
      verified := ecdh_verified_comb combCode_ifma hL hI hII hO hK
      spSafe := exchangeIfma_codeSp } .evex
      (VG.Proof.EcKey.X86_64.Scrub.exchangeOut_consts _ _ Impl.Fe48.X86_64.P521C6.ecdhConsts Spec.Ecdh.P521.wideScratchWords)

/-- `exchangeIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeIfma_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP521Ifma
      ((Spec.Ecdh.P521.exchangeApi Spec.Ecdh.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.Fe48.X86_64.P521C6.ecdhConsts) (24 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP521IfmaS) (n := 24) (exchangeIfma_scrubbed.body hL hI hII hO hK)
    (VG.Proof.EcKey.X86_64.Scrub.exchangeOut_consts _ _ Impl.Fe48.X86_64.P521C6.ecdhConsts Spec.Ecdh.P521.wideScratchWords)
    (exchangeIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))


end VG.Proof.Ecdh.X86_64.P521
