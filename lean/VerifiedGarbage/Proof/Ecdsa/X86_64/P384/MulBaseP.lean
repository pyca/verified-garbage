module

-- separate module: `vg_p384_mul_base` by the comb of products in pairs, a long proof that builds alongside the
-- other proofs `P384/Verified` imports rather than after them, in that module itself.

public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.HambPlanes
public import VerifiedGarbage.Proof.P384.X86_64.PairComb
import VerifiedGarbage.Proof.Weierstrass.X86_64.BitPlanes
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# `vg_p384_mul_base` by the comb of products in pairs on x86-64

`Cfg.mulBaseH p384h4` (`Impl/Ecdsa/X86_64.lean`) for the baseline's P-384 (`p384s`): `k + c₀` into `DX`
(`n + 1` words), the planes of its low 384 bits (`bitsPl_ok`), then the comb with its products in pairs on
the table by columns at `VG_P384_HCOMB64` (`Pairs.combP_ok`), whose scalars all give `[k]G` (`p384h4.fix` is
empty): `mulBodyOk_p384s`, what `MulBaseOkI` asks of the configuration's body.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64
open VG.Proof.P384.X86_64.Pairs (PK CFix CPost combP_ok CW cWr PCtx cSl)
open VG.Impl.P384.X86_64.Pairs (RSIW RBXW)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-- The pairs comb's slots in `p384s`'s working space. -/
private theorem pk_p384s : PK (p384s.combCfgHJ p384h4) (p384s.sl ONE) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem p384_eq : Spec.P384.curve.p = VG.Proof.P384.X86_64.Pairs.p384 := by
  rw [show Spec.P384.curve.p = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 by decide +kernel]

private theorem scal_p384s (o a b : Nat) :
    scalCode (.block (opCode (p384s.combCfgHJ p384h4).M (.add o a b))) = true ∧
      scalCode (.block (opCode (p384s.combCfgHJ p384h4).M (.sub o a b))) = true := by
  have e1 : (p384s.combCfgHJ p384h4).M.n = 6 := rfl
  have e2 : (p384s.combCfgHJ p384h4).M.adx = false := rfl
  generalize (p384s.combCfgHJ p384h4).M = M at e1 e2 ⊢
  constructor
  · cases hs : M.sparse <;>
    simp [scalCode, opCode, VG.Impl.Mont.X86_64.add, addR, csub, csubS, csubM, selects, loads, chain, stores, low,
      acc, top, scalarI, e1, hs, p384MaskR, p384AddR]
  · cases hs : M.sparse <;>
    simp [scalCode, opCode, VG.Impl.Mont.X86_64.sub, sub384, subR, masked, loads, chain, stores, low, acc, p384MaskR,
      p384AddR, scalarI, e1, e2, hs]

private theorem cSl_list {x : Nat} (h : cSl x) :
    x ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208] := h

private theorem pctx_p384s : PCtx (p384s.combCfgHJ p384h4).M size cSl where
  lay := by
    have e1 : (p384s.combCfgHJ p384h4).M.n = 6 := rfl
    have e2 : (p384s.combCfgHJ p384h4).M.mo = 64 := rfl
    have e3 : (p384s.combCfgHJ p384h4).M.tmp = 4048 := rfl
    have hs : size = 8192 := rfl
    refine ⟨fun x hx => ?_, fun x y hx hy hne => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [e1] <;>
      [rw [hs]; skip; rw [e2]; rw [e3]]
    · have key : ∀ x ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208],
          x + 8 * 6 ≤ 8192 := by decide
      exact key x (cSl_list hx)
    · have key : ∀ x ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208],
          ∀ y ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208],
          x ≠ y → x + 8 * 6 ≤ y ∨ y + 8 * 6 ≤ x := by decide
      exact key x (cSl_list hx) y (cSl_list hy) hne
    · have key : ∀ x ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208],
          x + 8 * 6 ≤ 64 ∨ 64 + 8 * 6 ≤ x := by decide
      exact key x (cSl_list hx)
    · have key : ∀ x ∈ [736, 784, 832, 1408, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1504, 256, 208],
          x + 8 * 6 ≤ 4048 ∨ 4048 + 8 * 6 ≤ x := by decide
      exact key x (cSl_list hx)
  n6 := rfl
  mo := rfl
  tmp := rfl
  out := fun x hx y h1 h2 ht => by
    have hx' := cSl_list hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    simp only [VG.Proof.P384.X86_64.Pairs.Tmp, VG.Impl.P384.X86_64.Pairs.P1L, VG.Impl.P384.X86_64.Pairs.P2L,
      VG.Impl.P384.X86_64.Pairs.O1W, VG.Impl.P384.X86_64.Pairs.CTR, VG.Impl.P384.X86_64.Pairs.P2H] at ht
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  sz := by show 4096 ≤ 8192; decide
  sz' := by show 8192 ≤ 2 ^ 31; decide
  addE o a b := by
    have e1 : (p384s.combCfgHJ p384h4).M.n = 6 := rfl
    show VG.Impl.Mont.X86_64.add _ o a b = _
    unfold VG.Impl.Mont.X86_64.add
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [e1]; decide))]
  subE o a b := by
    have e1 : (p384s.combCfgHJ p384h4).M.n = 6 := rfl
    have e2 : (p384s.combCfgHJ p384h4).M.adx = false := rfl
    have e3 : (p384s.combCfgHJ p384h4).M.sparse = true := by decide +kernel
    show VG.Impl.Mont.X86_64.sub _ o a b = _
    unfold VG.Impl.Mont.X86_64.sub
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [e2]; simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨e3, e1⟩)]
  ne0 x hx := by
    have hx' := cSl_list hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    omega
  scal := scal_p384s

/-- What the comb of products in pairs needs of a configuration and its signed comb: P-384's, on the table by
columns at `t`, with no scalars to fix. -/
structure PairsFacts (c : Cfg) (h : HCombData) : Prop where
  cols : h.cols = true
  fix : h.fix = []
  n6 : c.n = 6
  w6 : h.d.w = 6
  s4 : h.s = 4
  nc : c.hcombNc h.d h.s = 16
  pk : PK (c.combCfgHJ h) (c.sl ONE)
  ctx : PCtx (c.combCfgHJ h).M size cSl
  hp : c.C.p = VG.Proof.P384.X86_64.Pairs.p384
  tb : TCombCfg.tblBytes { c.combCfgHJ h with tsym := h.d.tsym } = 3072
  dblA : h.dblA = false

variable {c : Cfg}

/-- `vg_<curve>_mul_base`'s body by the comb of products in pairs (`Cfg.mulBaseH` with `h.cols`): `R = [k]G`
for the scalar `k < n` in `K`, having written only what `[k]G` may write (`gW`). -/
theorem mulBaseHP_ok (hc : BaseCfgOk c) (hC : Law c.C) {h : HCombData} {P : Point c.C} (hf : HCombJFacts c h P)
    (hq : PairsFacts c h) {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p) (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0)
    (hTc : TblMem s (s.syms h.d.tsym) (tcombWordsCols c.n h.d.tbl))
    (houtc : ∀ i < (tcombWordsCols c.n h.d.tbl).length, ∀ b < 8,
      size ≤ ofs base (s.syms h.d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (c.mulBaseH h).inline s fun s' => KeepRegs (powClob c.n) s s' ∧ Unch base (gW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (wordsVal s.mem base (c.sl K) c.n < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX))
        (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
        (mul (wordsVal s.mem base (c.sl K) c.n) (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hn := hs.nowrap
  have hN := hf.N
  obtain ⟨k, hk0⟩ : ∃ k, wordsVal s.mem base (c.sl K) c.n = k := ⟨_, rfl⟩
  rw [hk0]
  obtain hk : k < 2 ^ (64 * c.n) := hk0 ▸ wordsVal_lt s.mem base (c.sl K) c.n
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0 h.d h.s = (2 ^ c.hcombN h.d h.s - 1 - c.C.n) / 2 := rfl
  obtain hpN : 2 ^ c.hcombN h.d h.s ≤ 2 ^ (64 * c.n) := Nat.pow_le_pow_right (by decide) hN
  obtain hc0 : c.hcombC0 h.d h.s < 2 ^ (64 * c.n) := by rw [hc0d]; omega_arith
  obtain hDX : c.sl DX + 8 * (c.n + 1) ≤ c.sl DZ := by
    simp (disch := sl_ne) only [sl_eq]; simp only [DX, DZ]; omega_arith
  obtain hDZ := sl_lt c (i := DZ) (j := K) (by decide)
  obtain hKle := sl_le c h7 (i := K) (by decide)
  obtain hbl := bitsAt_le c h7 (j := 0) (by decide)
  unfold Cfg.mulBaseH
  rw [hq.cols, hq.fix]
  show WP isa (.seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl DX) (c.hcombC0 h.d h.s)))
    (.seq (bitsPl h.s (c.hcombN h.d h.s) (c.sl DX) (bitsAt c.n 0))
    (.seq (Impl.P384.X86_64.Pairs.combP (c.combCfgHJ h) h.d.tsym (c.sl ONE)).inline (.block ([] : List Instr))))) s _
  -- `k + c₀` into `DX`.
  refine WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl DX)
    (c := c.hcombC0 h.d h.s) h0 hKle (by omega_arith) (Or.inr (by omega_arith)) (by omega_arith)
    (by rw [hk0]; omega_arith)) fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hk0] at e₁
  -- The planes of its low `N` bits.
  obtain eN2 : c.hcombN h.d h.s = h.s * (h.d.w * c.hcombNc h.d h.s) := by
    unfold Cfg.hcombN; rw [Nat.mul_comm h.d.w h.s, Nat.mul_assoc]
  obtain hNc := hf.nc
  obtain hw := hf.w
  obtain hDXl := sl_le c h7 (i := DX) (by decide)
  obtain hDXb := sl_below_bits c (i := DX) (by decide) 0 0 (.inl (by decide))
  have hb := bitsPl_ok hs₁ (s := h.s) (a := 8 / h.s) (M := h.d.w * c.hcombNc h.d h.s) (n := c.n) (src := c.sl DX)
    (dst := bitsAt c.n 0) hf.sa (by rw [← eN2]; exact hf.N8)
    (Nat.mul_pos (by omega_arith) (by omega_arith)) (by rw [← eN2]; exact hN) (by rw [← eN2]; omega_arith)
    (by rw [← eN2]; omega_arith) (by rw [← eN2]; omega_arith) (Or.inl (by rw [← eN2]; omega_arith))
  rw [← eN2] at hb
  refine WP.seq (WP.mono_syms hb fun s₂ ⟨b₂, k₂, O₂'⟩ sy₂ => ?_)
  obtain O₂ : Outside base (bitsAt c.n 0) (64 * c.n) s₁.mem s₂.mem := O₂'.mono (Nat.le_refl _) (by omega_arith)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [wordsVal_low, e₁] at b₂
  obtain U₂ : Unch base (slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)]) s.mem s₂.mem :=
    (unch_DX h0 O₁.unch).trans O₂.unch
  obtain ap₂ : ∀ {i}, i < 45 → i ∉ [DX, DY, TMP] →
      ∀ w ∈ slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro i hi hl
    refine apart_append (apart_slW fun h' => hl ?_) fun w hw => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega_using [h']
    · rw [List.mem_singleton.mp hw]
      exact Or.inl (sl_below_bits c hi 0 0 (.inl fun e => hl (by rw [e]; decide)))
  obtain hmp₂ : wordsVal s₂.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch U₂ h7 hn (i := MP) (by decide) (ap₂ (by decide) (by decide))).trans hmp
  obtain hz₂ : wordsVal s₂.mem base (c.sl ZERO) c.n = 0 :=
    (sv_unch U₂ h7 hn (i := ZERO) (by decide) (ap₂ (by decide) (by decide))).trans hz
  have hn6 := hq.n6
  obtain hsl : ∀ i, c.sl i = slot 6 (if i = TMP then 83 else if i = 83 then TMP else i) := fun i => by
    unfold Cfg.sl; rw [hn6]; rfl
  obtain eZ : c.sl ZERO = 208 := by rw [hsl]; rfl
  obtain eB6 : bitsAt 6 0 = 2224 := rfl
  obtain eBits : bitsAt c.n 0 = 2224 := by rw [hn6]; rfl
  obtain ⟨B, hB⟩ : ∃ B, B = (k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s := ⟨_, rfl⟩
  obtain eN : c.hcombN h.d h.s = 384 := by rw [eN2, hq.nc, hq.s4, hq.w6]
  obtain hTM₂ : TblMem s₂ (s.syms h.d.tsym) (tcombWordsCols c.n h.d.tbl) :=
    hTc.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact sl_le c h7 (by decide)
      · rw [List.mem_singleton.mp hw]; exact Nat.le_trans (Nat.add_le_add_left (by omega_arith) _) hbl) houtc
  haveI : NeZero c.C.p := ⟨by omega_arith⟩
  obtain hU : UnitMod c.C.p (2 ^ (64 * 6)) := unitMod_pow_two hc.p_odd _
  obtain hF : CFix (c.combCfgHJ h) h.d.tsym c.C P base size B (s.syms h.d.tsym) h.d.tbl s₂ := by
    refine ⟨hq.ctx, hq.hp, modP_of hc hmp₂, by rw [eZ, hn6] at hz₂; exact hz₂, fun q hq' => ?_,
      by rw [sy₂, sy₁], by rw [hn6] at hTM₂; exact hTM₂, by rw [hn6] at houtc; exact houtc,
      by have := hf.hamb; rwa [hq.nc, hq.w6, hq.s4] at this, hU, hC, hf.am3 hq.dblA,
      zDvd_of_hVals hC hf.ord (hValsHJ hc hf), hq.tb, by decide, (hValsHJ hc hf).one_lt, ?_⟩
    · have hqN : q < c.hcombN h.d h.s := by rw [eN]; exact hq'
      have e := b₂ q hqN
      rw [eBits] at e
      rw [e, planes_mod (by rw [← eN2, eN, hn6]) q, hB, planes_mod (by rw [eN]) q, hq.nc, hq.s4, hq.w6]
    · have e := (hValsHJ hc hf).one
      have e6 : (c.combCfgHJ h).M.n = 6 := hn6
      rw [e6] at e
      exact e
  obtain hsafe : HSafeZ c.C B 6 4 16 (k < c.C.n ∧ ∀ f ∈ h.fix, f.1 ≠ k) := by
    have hs0 : HSafeZ c.C B h.d.w h.s (c.hcombNc h.d h.s) (k < c.C.n ∧ ∀ f ∈ h.fix, f.1 ≠ k) := by
      subst hB; exact fun ⟨hk', hfx⟩ => hf.hsafe k hk' hfx
    rwa [hq.nc, hq.s4, hq.w6] at hs0
  refine WP.seq (WP.mono (combP_ok hq.pk hF hsafe hs₂) fun t₃ hP => WP.block_nil ?_)
  obtain ⟨kp, hm₃, hmod₃, hlt₃, hrep₃, -⟩ := hP
  obtain kp' : KeepRegs (powClob c.n) s₂ t₃ := by rw [hn6]; exact kp
  obtain eX : c.sl RX = 736 := by rw [hsl]; rfl
  obtain eY : c.sl RY = 784 := by rw [hsl]; rfl
  obtain eZ' : c.sl RZ = 832 := by rw [hsl]; rfl
  refine ⟨?_, ?_, hmod₃, fun x hx => ?_, fun hlt => ?_⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    exact ((k₁.mono c₁).trans (k₂.mono c₂)).trans kp'
  · intro x hx
    simp only [gW, slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    obtain sRX : c.sl RX = 736 := by rw [hsl]; rfl
    obtain sRY : c.sl RY = 784 := by rw [hsl]; rfl
    obtain sRZ : c.sl RZ = 832 := by rw [hsl]; rfl
    obtain sTX : c.sl TX = 1024 := by rw [hsl]; rfl
    obtain sTY : c.sl TY = 1072 := by rw [hsl]; rfl
    obtain sTZ : c.sl TZ = 1120 := by rw [hsl]; rfl
    obtain sPT : c.sl PT = 1504 := by rw [hsl]; rfl
    obtain sT0 : c.sl T0 = 1168 := by rw [hsl]; rfl
    obtain sT1 : c.sl T1 = 1216 := by rw [hsl]; rfl
    obtain sT2 : c.sl T2 = 1264 := by rw [hsl]; rfl
    obtain sT3 : c.sl T3 = 1312 := by rw [hsl]; rfl
    obtain sT4 : c.sl T4 = 1360 := by rw [hsl]; rfl
    obtain sT5 : c.sl T5 = 1408 := by rw [hsl]; rfl
    obtain sDX : c.sl DX = 880 := by rw [hsl]; rfl
    obtain sDY : c.sl DY = 928 := by rw [hsl]; rfl
    obtain sDZ : c.sl DZ = 976 := by rw [hsl]; rfl
    obtain sTMP : c.sl TMP = 4048 := by rw [hsl]; rfl
    obtain sEM : c.sl EM = 1984 := by rw [hsl]; rfl
    simp only [sRX, sRY, sRZ, sTX, sTY, sTZ, sPT, sT0, sT1, sT2, sT3, sT4, sT5, sDX, sDY, sDZ, sTMP, sEM, hn6, eB6] at hx
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := hx
    have hnc : ¬ CW (ofs base x) := by
      intro hcw
      rcases hcw with ((⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩) | ⟨o, ho, b1, b2⟩) | ⟨b1, b2⟩ | ⟨b1, b2⟩
      · simp only [VG.Impl.P384.X86_64.Pairs.P1L, VG.Impl.P384.X86_64.Pairs.P2L] at b1 b2; omega
      · simp only [VG.Impl.P384.X86_64.Pairs.O1W, VG.Impl.P384.X86_64.Pairs.CTR] at b1 b2; omega
      · simp only [VG.Impl.P384.X86_64.Pairs.P2H] at b1 b2; omega
      · simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · simp only [RSIW] at b1 b2; omega
      · simp only [RBXW] at b1 b2; omega
    rw [hm₃ x hnc]
    refine U₂ x fun w hw => ?_
    simp only [slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    simp only [sDX, sDY, hn6, eB6] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [hn6]
    rw [eX, eY, eZ'] at hx
    exact hlt₃ x hx
  · have R' := hrep₃ ⟨hlt, by rw [hq.fix]; intro f hf'; nomatch hf'⟩
    obtain hN1 : 1 ≤ c.hcombN h.d h.s := by rw [eN]; decide
    obtain hnle : c.C.n ≤ 2 ^ c.hcombN h.d h.s := Nat.le_of_lt hf.nlt
    rw [hHi_zero, show 16 * 6 * 4 = c.hcombN h.d h.s by rw [eN], hB, Nat.mod_mod, hc0d,
      hamb_final hC hf.hamb.onP hf.hamb.dbl hf.hamb.ord hlt hnle hN1 hc.n_odd] at R'
    rw [eX, eY, eZ', hn6]
    exact R'


/-- `p384h4`'s facts for the comb of products in pairs. -/
private theorem pairsFacts_p384s (hnc : p384s.hcombNc p384h4.d p384h4.s = 16) :
    PairsFacts p384s p384h4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, hnc, pk_p384s, pctx_p384s, p384_eq, rfl, rfl⟩

/-- `vg_p384_mul_base`'s body for the baseline (`p384s`), by the comb of products in pairs on the table by
columns (`mulBaseHP_ok`), what `MulBaseOkI` asks of it. -/
theorem mulBodyOk_p384s (hc : BaseCfgOk p384s) (hC : Law p384s.C) {P : Point p384s.C}
    (hf : HCombJFacts p384s p384h4 P) (hnc : p384s.hcombNc p384h4.d p384h4.s = 16) :
    MulBodyOk p384s p384h4.d := fun hs hmp hz hTc houtc _ => by
  rw [combWords_cols (c := p384s) rfl] at hTc houtc
  show WP isa (p384s.mulBaseH p384h4).inline _ _
  exact mulBaseHP_ok hc hC hf (pairsFacts_p384s hnc) hs hmp hz hTc houtc

end VG.Proof.Ecdsa.X86_64.P384
