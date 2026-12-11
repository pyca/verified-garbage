module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.HambTail
public import VerifiedGarbage.Proof.P521.HComb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P521.PrimeOrder
import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.Framework.TaintSum
import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.Framework.TaintSum
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-521 on x86-64 with AVX512_IFMA: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the comb in vectors, between saving and restoring the
callee-saved registers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv)
open VG.Proof.Fe48.X86_64.Comb (words_eq)
open VG.Proof.Fe48.X86_64.P521.Comb (TabS)
open VG.Proof.Fe48.X86_64.P521.HComb (HV hcomb_ok hfW)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- The signed comb's entries. -/
def xyH (j e : Nat) : Fin p × Fin p := (Fin.ofNat p (combAt Impl.P521.hcomb j e).1, Fin.ofNat p (combAt Impl.P521.hcomb j e).2)

theorem tbl_at {m : Mem} {T : Addr} (a b : Nat) : wordsVal m (T + BitVec.ofNat 64 a) b 9 = wordsVal m T (a + b) 9 :=
  words_eq 9 b (a + b) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

theorem mont_xy {R : Nat} (hR : UnitMod p R) (hp : 0 < p) {a b X Y : Nat} (ex : X = a * R % p) (ey : Y = b * R % p) :
    (X < p ∧ Y < p) ∧ (Fin.ofNat p a, Fin.ofNat p b) = (toM p R X, toM p R Y) := by
  subst ex ey
  rw [toM_mont hR, toM_mont hR]
  exact ⟨⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩, rfl⟩

theorem hlen38 : Impl.P521.hcomb.length = 38 := by decide +kernel

/-- Every table has 64 points (checked by `List.all`, which walks the tables once). -/
theorem hrows : ∀ j < 38, (Impl.P521.hcomb.getD j []).length = 64 := by
  have h := List.all_eq_true.mp (show Impl.P521.hcomb.all (·.length == 64) = true by decide +kernel)
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen38 ▸ hj), Option.getD_some]
  exact beq_iff_eq.mp (h _ (List.getElem_mem _))

theorem hW_length {R : Nat} : (tcombWords 9 R p Impl.P521.hcomb).length = 43776 :=
  (Proof.Weierstrass.tcombWords_length (n := 9) (R := R) (p := p) (H := 64) hlen38 hrows).trans rfl

theorem tabH_of {base T : Addr} {s : State} (hs : s.syms "VG_P521_HCOMB" = T) (hp : p % 2 = 1)
    (hl : p < 2 ^ (64 * 9)) (hT : TblMem s T (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.hcomb))
    (hout : ∀ i < (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.hcomb).length, ∀ b < 8,
      8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) : TabS "VG_P521_HCOMB" 38 base T xyH s := by
  rw [hW_length] at hout
  refine ⟨hs, by have := hT.rd; rw [hW_length] at this; exact this, fun i hi => ?_, fun j hj e he => ?_⟩
  · have := hout (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    exact this
  · have hx : ∀ x, x * 2 ^ (64 * 9) % p < p := fun x => Nat.mod_lt _ (by omega_using [hp])
    obtain ⟨ex, ey⟩ := tbl_entry hT hlen38 hrows hj he (Nat.lt_trans (hx _) hl) (Nat.lt_trans (hx _) hl)
    rw [tbl_at, show j * (16 * 9 * 64) + 16 * 9 * e = 9216 * j + 144 * e by omega_using []] at ex
    rw [tbl_at, show j * (16 * 9 * 64) + (16 * 9 * e + 8 * 9) = 9216 * j + 144 * e + 72 by omega_using []] at ey
    have hR := unitMod_pow_two hp (64 * 9)
    have h0 : 0 < p := by omega_using [hp]
    clear hx hl
    generalize 2 ^ (64 * 9) = R at ex ey hR ⊢
    exact mont_xy hR h0 ex ey

/-- The signed comb's point, `[(n + 1) / 2]G`. -/
abbrev PH : Point Spec.P521.curve := ptN Spec.P521.curve Proof.P521.hcombP

theorem hv_of (hL : Law Spec.P521.curve) : HV PH xyH where
  law := hL
  am3 := by unfold AM3; decide +kernel
  prime := Proof.P521.primeOrder
  onP := (Proof.P521.hcombOk hL).onP
  ne := by simp [PH, ptN]
  tab c hc e he := (Proof.P521.hcombOk hL).entry c hc e he

theorem p521xh_C : p521xh.C = p521x.C := rfl

theorem p521xh_sh : p521xh.sh = 7 := by
  unfold Cfg.sh
  rw [p521xh_C]
  exact p521x_sh

theorem p521xh_ok (hI : InvSounds) : CfgOk p521xh where
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
  p_odd := (p521x_ok hI).p_odd
  n_odd := (p521x_ok hI).n_odd
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := (p521x_ok hI).p_ge
  n_ge := (p521x_ok hI).n_ge
  p_lt_2n := (p521x_ok hI).p_lt_2n
  minv_p := (p521x_ok hI).minv_p
  red_p := (p521x_ok hI).red_p
  red_n := (p521x_ok hI).red_n
  minv_n := (p521x_ok hI).minv_n
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask _ := ⟨by decide, by decide⟩
  sh := by rw [p521xh_sh]; decide
  comb _ h := by cases h
  inv := (p521x_ok hI).inv
  inv_n := (p521x_ok hI).inv_n
  window_am3 := (p521x_ok hI).window_am3
  comb_am3 _ h := by cases h
  am3 := (p521x_ok hI).am3
  even := (p521x_ok hI).even

theorem p521xh_hcomb (hL : Law Spec.P521.curve) : HCombOk p521xh p521HComb 2 PH :=
  ⟨Proof.P521.hcombOk hL, by decide, by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide⟩

theorem hnc38 : p521xh.hcombNc p521HComb 2 = 38 := rfl

/-- What `vg_p521_mul_base_ifma` writes: where it keeps the callee-saved registers, the incomplete part's and the end's. -/
abbrev mbWH : List (Nat × Nat) := (2152, 72) :: hfW ++ hW p521xh

theorem fixed_mbWH : FixedOk p521xh mbWH := by unfold FixedOk; decide

theorem apart_mbWH : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ mbWH, p521xh.sl i + 8 * p521xh.n ≤ w.1 ∨ w.1 + w.2 ≤ p521xh.sl i := by
  decide

theorem words9 {c : Cfg} (hn : c.n = 9) (hp : c.C.p = p) (d : CombData) : c.combWords d = tcombWords 9 (2 ^ (64 * 9)) p d.tbl := by
  unfold Cfg.combWords Cfg.R
  rw [hn, hp]

theorem wordsH : p521xh.combWords p521HComb = tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.hcomb := words9 rfl rfl p521HComb

theorem tm9 {n : Nat} (hn : n = 9) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

theorem saved_atH : ∀ q ∈ p521xh.mulBaseSaved, 2152 ≤ q.2 ∧ q.2 + 8 ≤ 2224 := by decide

/-- The function inlined at every depth: the comb's additions inlined in the end. -/
theorem mulBase_inlineAll : mulBaseP521Ifma.inlineAll =
    .seq (.block (Spill.saveCode .rdi p521xh.mulBaseSaved)) (.seq (Impl.Fe48.X86_64.P521.HComb.comb p521xh.MP' p521hU).inline
      (.seq (p521xh.hTailB p521HComb (Impl.Fe48.X86_64.P521.Comb.KD + 8) p521hU
          (fprogB (p521xh.combCfgG p521HComb 2).M (rcb3m (p521xh.combCfgG p521HComb 2).S (p521xh.combCfgG p521HComb 2).A
            (p521xh.combCfgG p521HComb 2).E (p521xh.combCfgG p521HComb 2).D))
          (fprogB (p521xh.combCfgG p521HComb 2).M (rcb3 (p521xh.combCfgG p521HComb 2).S (p521xh.combCfgG p521HComb 2).A
            (p521xh.combCfgG p521HComb 2).E (p521xh.combCfgG p521HComb 2).D))).inline
        (.block (Spill.restoreCode .rdi p521xh.mulBaseSaved)))) := by kernel_rfl

theorem mulBaseIfma_gMul (hI : InvSounds) (hL : Law Spec.P521.curve) :
    GMul p521xh true mulBaseP521Ifma.inlineAll mbWH := by
  have hc := (p521xh_ok hI).toBaseCfgOk
  have hd := p521xh_hcomb hL
  refine ⟨fixed_mbWH, apart_mbWH, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of_gtab (c := p521xh) (d := p521HComb) rfl hp hS.rd hS.unch
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hS.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  rw [mulBase_inlineAll]
  refine WP.seq (WP.mono_syms (Spill.save_ok .rdi p521xh.mulBaseSaved s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atH q hq
    exact ⟨_, hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(2152, 72)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atH q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr p521xh.mulBaseSaved := m₁ ▸ Spill.saveMem_saved _ _ _ _ (mulBaseSaved_spill hc (by decide))
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  rw [wordsH] at hTM₁ hout
  have hk : wordsVal s₁.mem base 2296 9 = kv p521xh s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  have hT₁ := tabH_of (base := base) (s := s₁) (by rw [sy₁]; rfl) (by decide +kernel) (by decide +kernel) hTM₁ hout
  refine WP.seq (WP.mono_syms (hcomb_ok (P := PH) ⟨rfl, rfl, rfl⟩ hs₁ (modP_of hc F₁.mp) hT₁ (by decide +kernel))
    fun s₂ ⟨hs₂, K₂, U₂, M₂, L₂, B, hB, hBk, hR⟩ sy₂ => ?_)
  have F₂ := F₁.unch hc.n10 hn (W := hfW) (by unfold FixedOk; decide) U₂
  have hTM₂ := hTM₁.of_unch (s' := s₂) (by rw [K₂.rd, K₂.wr]) U₂ (by decide) hout
  rw [← wordsH] at hTM₂ hout
  have hB' : wordsVal s₂.mem base 3032 9 = B := by
    have h1 := congrArg (· / 2 ^ 64) hB
    simp only [wordsVal, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (word s₂.mem base 3024).isLt,
      Nat.zero_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 64)] at h1
    exact h1
  have v := hv_of hL
  have hu := unitMod_pow_two hc.p_odd (64 * p521xh.n)
  have hu' : UnitMod p521xh.C.p (2 ^ (64 * (p521xh.combCfgG p521HComb 2).M.n)) := unitMod_pow_two hc.p_odd _
  have hM3 : AM3 p521xh.C := (p521xh_ok hI).am3
  have hLay := tcombLayH hc hd
  have hEM (t : State) (e : wordsVal t.mem base (p521xh.sl EM) p521xh.n = p521xh.mont p521xh.C.b) :
      tmv p521xh.C (p521xh.combCfgG p521HComb 2).M.n base t (p521xh.combCfgG p521HComb 2).S.b3 = Fin.ofNat p521xh.C.p p521xh.C.b ∧
      wordsVal t.mem base (p521xh.combCfgG p521HComb 2).S.b3 (p521xh.combCfgG p521HComb 2).M.n < p521xh.C.p := by
    have e1 : (p521xh.combCfgG p521HComb 2).S.b3 = p521xh.sl EM := rfl
    have e2 : (p521xh.combCfgG p521HComb 2).M.n = p521xh.n := rfl
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · dsimp only [tmv]; rw [e]; unfold Cfg.mont Cfg.R; exact toM_mont hu
    · rw [e]; exact Nat.mod_lt _ (by have := hc.p_ge; omega)
  refine WP.seq (WP.mono_syms (htail_ok (c := p521xh) (d := p521HComb) (P := PH) (src := 3032) (u := 7232) hc hL hd
    (by decide) hs₂ F₂.mp F₂.zero (by decide) (by decide) (by decide) hB' (by rw [sy₂, sy₁]; exact hTM₂) (by rw [sy₂, sy₁]; exact hout) (by
      have := (hR v).2; rw [← tm9 (n := 9) rfl, ← tm9 (n := 9) rfl, ← tm9 (n := 9) rfl] at this
      rw [hnc38, show p521xh.sl RX = 1072 from rfl, show p521xh.sl RY = 1144 from rfl, show p521xh.sl RZ = 1216 from rfl,
        show p521xh.n = 9 from rfl]
      exact this)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact L₂ _ (by decide))
    (by
      have := (hR v).1; rw [← tm9 (n := 9) rfl, ← tm9 (n := 9) rfl, ← tm9 (n := 9) rfl] at this
      rw [hnc38, show p521xh.n = 9 from rfl]
      exact this)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact L₂ _ (by decide))
    (fun t₀ e₀ => m3Add_at hLay hL hM3 hu' (hEM t₀ e₀).1 (hEM t₀ e₀).2)
    (fun t₀ e₀ => m3Dbl_at hLay hL hM3 hu' (hEM t₀ e₀).1 (hEM t₀ e₀).2 false))
    fun s₃ ⟨K₃, U₃, M₃, L₃, R₃⟩ sy₃ => ?_)
  have Ust : Unch base mbWH s.mem s₃.mem := ((U₁.trans U₂).trans U₃).cover (by decide)
  have sv₃ : Spill.Saved s₃.mem base s.gpr p521xh.mulBaseSaved := fun q hq => by
    have := saved_atH q hq
    refine ((U₂.trans U₃).word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap := (by decide : ∀ w ∈ hfW ++ (tcombW (p521xh.combCfgG p521HComb 2) ++
      [(bitsAt p521xh.n 0, 64 * p521xh.n), (p521xh.sl EM, 8 * p521xh.n)]), 2224 ≤ w.1 ∨ w.1 + w.2 ≤ 2152) w hw
    omega_using [ap, this]
  have k23 : ∀ r ∈ invClob 9 ++ [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .rbx], r ∈ powClob p521xh.n := by decide
  have rdi₃ : s₃.gpr .rdi = base := by rw [K₃.gpr _ (by decide), K₂.gpr _ (by decide), g₁, hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi p521xh.mulBaseSaved s.gpr s₃ (by decide) (fun q hq => ?_) (by rw [rdi₃]; exact sv₃))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₃, K₃.wr, K₂.wr, wr₁]
    have := saved_atH q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  have tv (x : Nat) : tmv p521xh.C p521xh.n base s' x = tmv p521xh.C p521xh.n base s₃ x := by unfold tmv; rw [ms]
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₃.rd, K₂.rd, rd₁], by rw [wrs, K₃.wr, K₂.wr, wr₁]⟩, by rw [ms]; exact Ust,
    by rw [ms]; exact M₃, by rw [ms]; exact L₃, fun _ h' => ?_⟩
  · by_cases h : r ∈ p521xh.mulBaseSaved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₃.gpr r hr, K₂.gpr r (fun h => hr (k23 r h)), g₁]
  · have eB : B = kv p521xh s₀ + Impl.Fe48.X86_64.P521.HComb.c0 := by
      rw [← hk]; exact hBk (by rw [hk]; exact h')
    have key : @zmul p521xh.C (hHi B 7 2 38 0) PH = mul (kv p521xh s₀) (G p521xh.C) := by
      rw [hHi_zero, eB, show (38 * 7 * 2 : Nat) = 532 from rfl]
      have hN : p521xh.C.n ≤ 2 ^ 532 := by rw [show (532 : Nat) = p521xh.hcombN p521HComb 2 from rfl]; exact hd.n_le
      unfold Impl.Fe48.X86_64.P521.HComb.c0
      have hf := hamb_final (N := 532) hL hd.hamb.onP hd.hamb.dbl hd.hamb.ord h' hN (by decide) hc.n_odd
      exact hf
    rw [show hHi B p521HComb.w 2 (p521xh.hcombNc p521HComb 2) 0 = hHi B 7 2 38 0 from rfl, key] at R₃
    rw [tv, tv, tv]
    exact R₃

/-- The signed comb's words. -/
abbrev p521hW : List (BitVec 64) := p521xh.combWords p521HComb

theorem p521xh_combConsts : p521xh.combConsts = [("VG_P521_HCOMB", p521hW)] := rfl

theorem p521hW_length : p521hW.length = 43776 := hW_length

/-- The signed comb's tables' region, `8 · 43776` bytes at the static's address. -/
theorem p521h_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P521_HCOMB", p521hW)] = [⟨f "VG_P521_HCOMB", 350208⟩] := by
  rw [constRegions_single, p521hW_length]

/-- The memory of the contracts' witnesses: the signed comb's tables at `0x100000` (irreducible, as `satMem`). -/
@[irreducible] def satMemH : Mem := constMem 0x100000 p521hW

theorem satMemH_held : ∀ i < p521hW.length,
    satMemH.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521hW.getD i 0 := by
  unfold satMemH
  exact constMem_held _ _ (by rw [p521hW_length]; omega_using [])

/-- The signed comb's tables at the static `VG_P521_HCOMB`, held, not wrapping around, and apart from the regions
`wr`. -/
def TblHeldH (s : State) (wr : List Region) : Prop :=
  (∀ i < p521hW.length, s.mem.readW (s.syms "VG_P521_HCOMB" + BitVec.ofNat 64 (8 * i)) 64 = p521hW.getD i 0) ∧
  (s.syms "VG_P521_HCOMB").toNat + 350208 ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P521_HCOMB", 350208⟩ r

/-- `signX86_64` with the signed comb's tables, `VG_P521_HCOMB`, in place of the comb's. -/
def signX86_64H : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 132⟩
    let d : Region := ⟨s.gpr .rsi, 66⟩
    let digest : Region := ⟨s.gpr .rdx, 66⟩
    let k : Region := ⟨s.gpr .rcx, 66⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P521_HCOMB", 350208⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 132 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldH s [out, scratch, ret]
  post := signX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P521_HCOMB" = s₂.syms "VG_P521_HCOMB"

theorem pre_of_xh {s : State} (h : signX86_64H.pre s) : Pre p521xh s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521xh_combConsts, p521h_constRegions, show p521xh.C.len = 66 from rfl]; simp only [
    List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p521xh_combConsts]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · simp only [p521h_constRegions, List.mem_singleton] at ht; subst ht
    refine ⟨fit, fun r hr => hdw r ?_⟩
    rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `InlineOk`, calls nested two deep (`vg_p521_mul_base_ifma` calls the products), checked once for every
theorem that needs it. -/
theorem sign_inlineOk_ifma : signP521Ifma.InlineOkN 2 = true := by lit_decide

theorem sign_inlineAll_ifma : signP521Ifma.inlineAll = signP p521xh mulBaseP521Ifma.inlineAll := by kernel_rfl

theorem sign_x86_ifma (hL : Law Spec.P521.curve) (hI : InvSounds) (s : State) (hs : signX86_64H.pre s) :
    ∃ t s', Exec isa signP521Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64H.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okP (p521xh_ok hI).toBaseCfgOk hL (mulBaseIfma_gMul hI hL) (pre_of_xh hs)
  rw [← sign_inlineAll_ifma] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_ifma
  have hmx : signP521Ifma.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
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

-- The inversion's batches mod `p`, with the signed comb's static public.
taint_summary invPXSumH : (taintSym ["VG_P521_HCOMB"]) Proof.P521.X86_64.τI Proof.P521.X86_64.invPX

theorem sign_ct_ifma : ConstantTime isa signX86_64H.pre signX86_64H.pub signP521Ifma := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_HCOMB"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) signP521Ifma h).isSome = true := by
    taint_decide_sum [invPXSumH]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ hc
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem post_patchH (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64H.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) (hp : signX86_64H.post s b) :
    signX86_64H.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 132) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64H, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- `sign_call_x86` with AVX512_IFMA. -/
theorem sign_call_x86_ifma (hL : Law Spec.P521.curve) (hI : InvSounds) (s : State) (hs : signX86_64H.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signP521Ifma s t s' ∧ abiPreserved s s' ∧ signX86_64H.post s s' :=
  ok_of_inlineAll (k := signX86_64H) sign_inlineOk_ifma (by decide) (sign_x86_ifma hL hI)
    (fun s b hv u hs hc hp => post_patchH s b hv u hs hc hp) s ⟨hs, hc⟩

end VG.Proof.Ecdsa.X86_64.P521

