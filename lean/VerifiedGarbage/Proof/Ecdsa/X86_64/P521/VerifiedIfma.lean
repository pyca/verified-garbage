module

public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P521.HComb6
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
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
open VG.Proof.Fe48.X86_64.P521.HComb (HTab)
open VG.Impl.Ecdsa.X86_64 (p521xs p521s p521h)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

theorem tbl_at {m : Mem} {T : Addr} (a b : Nat) : wordsVal m (T + BitVec.ofNat 64 a) b 9 = wordsVal m T (a + b) 9 :=
  words_eq 9 b (a + b) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

theorem mont_xy {R : Nat} (hR : UnitMod p R) (hp : 0 < p) {a b X Y : Nat} (ex : X = a * R % p) (ey : Y = b * R % p) :
    (X < p ∧ Y < p) ∧ (Fin.ofNat p a, Fin.ofNat p b) = (toM p R X, toM p R Y) := by
  subst ex ey
  rw [toM_mont hR, toM_mont hR]
  exact ⟨⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩, rfl⟩

theorem p_lt9 {n m : Nat} (hn : n = 9) (hm : m = p) (h : m < 2 ^ (64 * n)) : p < 2 ^ (64 * 9) := by
  subst hn hm; exact h

theorem words9 {c : Cfg} (hn : c.n = 9) (hp : c.C.p = p) (hr : c.colsH = false) (d : CombData) :
    c.combWords d = tcombWords 9 (2 ^ (64 * 9)) p d.tbl := by
  unfold Cfg.combWords Cfg.R
  rw [hr, hn, hp]; rfl

theorem tm9 {n : Nat} (hn : n = 9) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

/-! ## The signed comb (`p521xs`) -/

theorem p521xs_combConsts : p521xs.combConsts = [("VG_P521_HCOMB6", p521sW)] := by
  have e := p521s_combConsts
  unfold Cfg.combConsts Cfg.combWords Cfg.R at e ⊢
  rw [show p521xs.comb = p521s.comb from rfl, show p521xs.gtab = p521s.gtab from rfl, show p521xs.C = p521s.C from rfl,
    show p521xs.n = p521s.n from rfl]
  exact e

theorem p521xs_sh : p521xs.sh = 7 := by
  unfold Cfg.sh
  rw [show Spec.Ecdsa.nBits p521xs.C = 521 from p521_nBits]
  rfl

theorem p521xs_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p521xs where
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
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
  mask _ := ⟨by decide, by decide⟩
  sh := by rw [p521xs_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ Proof.P521.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  inv_n _ := ⟨@hI _ p521xs.C.n_ne_zero Proof.P521.n_prime, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  invI _ := ⟨Or.inr ⟨rfl, by decide +kernel, by decide +kernel⟩, @hII _ _ (by
    show IsPrime Spec.P521.curve.p
    rw [show Spec.P521.curve.p =
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
      by decide +kernel]
    exact Proof.P521.prime_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151),
    @hII _ p521xs.C.n_ne_zero Proof.P521.n_prime⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ h := absurd h (by decide)

/-- The signed comb's entries. -/
def xyS (c e : Nat) : Fin p × Fin p := (Fin.ofNat p (combAt Impl.P521.hcomb6 c e).1, Fin.ofNat p (combAt Impl.P521.hcomb6 c e).2)

theorem hcomb6_shape : Impl.P521.hcomb6.length = 44 ∧ ∀ c < 44, (Impl.P521.hcomb6.getD c []).length = 32 :=
  Proof.Weierstrass.hamb_shape_of_check Proof.P521.hcomb6Checks

theorem htab_of {base T : Addr} {s : State} (hs : s.syms "VG_P521_HCOMB6" = T) (hp : p % 2 = 1) (hl : p < 2 ^ (64 * 9))
    (hT : TblMem s T (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.hcomb6))
    (hlen : (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.hcomb6).length = 25344)
    (hout : ∀ i < (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.hcomb6).length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    HTab base T xyS s := by
  rw [hlen] at hout
  refine ⟨hs, by have := hT.rd; rw [hlen] at this; exact this, fun i hi => ?_, fun j hj e he => ?_⟩
  · have := hout (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    exact this
  · have hx : ∀ x, x * 2 ^ (64 * 9) % p < p := fun x => Nat.mod_lt _ (by omega_using [hp])
    obtain ⟨ex, ey⟩ := tbl_entry hT hcomb6_shape.1 hcomb6_shape.2 hj he (Nat.lt_trans (hx _) hl) (Nat.lt_trans (hx _) hl)
    rw [tbl_at, show j * (16 * 9 * 32) + 16 * 9 * e = 4608 * j + 144 * e by omega_using []] at ex
    rw [tbl_at, show j * (16 * 9 * 32) + (16 * 9 * e + 8 * 9) = 4608 * j + 144 * e + 72 by omega_using []] at ey
    have hR := unitMod_pow_two hp (64 * 9)
    have h0 : 0 < p := by omega_using [hp]
    clear hx hl
    generalize 2 ^ (64 * 9) = R at ex ey hR ⊢
    exact mont_xy hR h0 ex ey

theorem hent_of (hL : Law Spec.P521.curve) : ∀ c < 44, ∀ e < 32,
    Rep Cv (xyS c e).1 (xyS c e).2 1 (zmul (hVal 6 2 c e) (ptN Cv Proof.P521.hcomb6P)) := fun c hc e he => by
  rw [(Proof.P521.hcomb6Ok hL).entry c hc e (by decide +revert)]
  exact rep_affine' hL _ _

/-- What `vg_p521_mul_base_pub_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbWS : List (Nat × Nat) := (2152, 72) :: VG.Proof.Fe48.X86_64.P521.Comb.fW

theorem n9S : p521xs.n = 9 := rfl

theorem saved_atS : ∀ q ∈ p521xs.mulBaseSaved, 2152 ≤ q.2 ∧ q.2 + 8 ≤ 2224 := by decide

/-- What a comb does at a state `s` with the scalar `k` at `K`: `[k]G` at `R`, below `p`, writing only `W`. -/
def CombAt (P : Prog isa) (W : List (Nat × Nat)) (base : Addr) (k : Nat) (s : State) : Prop :=
  WP isa P s fun t => KeepRegs (powClob 9) s t ∧ Unch base W s.mem t.mem ∧ ModOkW p521xs.MP' 8192 p t.mem base ∧
    (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
    (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv)))

/-- `[k]G` by any comb (`mulBaseWith`, its calls inlined), from any state with the constants, its table at
`VG_P521_HCOMB6` and the scalar at `K`, given what the comb does once the callee-saved registers are saved:
`[k]G` at `R`, below `p`, writing only what the comb does and `ACC`'s slot. -/
theorem mulBaseWith_ok {cmb : Prog isa} {W : List (Nat × Nat)} (hW : ∀ w ∈ W, 2224 ≤ w.1 ∨ w.1 + w.2 ≤ 2152)
    (hI : InvSounds) (hII : InvSoundsI) (hL : Law Spec.P521.curve)
    {base : Addr} {s : State} {g : Reg → BitVec 64} (hs : Scr s base wide) (hF : Fixed p521xs base g s.mem)
    (hTM : TblMem s (s.syms "VG_P521_HCOMB6") (p521xs.combWords p521h.d))
    (hout : ∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
      wide ≤ ofs base (s.syms "VG_P521_HCOMB6" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {k : Nat} (hkv : wordsVal s.mem base 2296 9 = k)
    (hcmb : ∀ s₁, Scr s₁ base 8192 → s₁.wr = s.wr → ModOkW p521xs.MP' 8192 p s₁.mem base →
      HTab base (s.syms "VG_P521_HCOMB6") xyS s₁ →
      (∀ c < 44, ∀ e < 32, Rep Cv (xyS c e).1 (xyS c e).2 1 (zmul (hVal 6 2 c e) (ptN Cv Proof.P521.hcomb6P))) →
      wordsVal s₁.mem base 2296 9 = k → CombAt cmb W base k s₁) :
    WP isa (.seq (.block (Spill.saveCode .rdi p521xs.mulBaseSaved ++ ([.movqR .rsi .xmm10] : List Instr))) (.seq cmb
      (.block (Spill.restoreCode .rdi p521xs.mulBaseSaved)))) s fun s' =>
      KeepRegs (powClob p521xs.n) s s' ∧ Unch base ((2152, 72) :: W) s.mem s'.mem ∧
      ModOkW p521xs.MP' size p521xs.C.p s'.mem base ∧
      (∀ x ∈ [p521xs.sl RX, p521xs.sl RY, p521xs.sl RZ], wordsVal s'.mem base x p521xs.n < p521xs.C.p) ∧
      (0 < k → k < p521xs.C.n → Rep p521xs.C (tmv p521xs.C p521xs.n base s' (p521xs.sl RX))
        (tmv p521xs.C p521xs.n base s' (p521xs.sl RY)) (tmv p521xs.C p521xs.n base s' (p521xs.sl RZ))
        (mul k (G p521xs.C))) := by
  have hc := (p521xs_ok hI hII).toBaseCfgOk
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  refine WP.seq (WP.mono_syms (Spill.save_park_ok .rdi p521xs.mulBaseSaved .rsi .xmm10 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atS q hq
    exact hs.wr.inRegions (Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this]))
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(2152, 72)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atS q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr p521xs.mulBaseSaved := m₁ ▸ Spill.saveMem_saved _ _ _ _ (mulBaseSaved_spill hc (by decide))
  have hs₁ : Scr s₁ base wide := ⟨by rw [g₁ _ (by decide)]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hF.unch hc.n10 (show Scr s base size from hs.mono (by decide)).nowrap (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (tcombWords 9 (2 ^ (64 * 9)) p p521h.d.tbl).length = 25344 := by
    have e := p521sW_length
    dsimp only [p521sW] at e
    rw [words9 (c := p521s) rfl rfl rfl p521h.d] at e
    exact e
  rw [words9 (c := p521xs) rfl rfl rfl p521h.d] at hTM₁ hout
  have hk : wordsVal s₁.mem base 2296 9 = k := (U₁.wordsVal (by decide) (by decide)).trans hkv
  refine WP.seq (WP.mono_syms (hcmb s₁ hs₁ wr₁ (modPW_of hc F₁.mp)
    (htab_of (by rw [sy₁]) (by decide +kernel) (p_lt9 (n := p521xs.n) (m := p521xs.C.p) rfl rfl hc.p_lt) hTM₁ hlen hout)
    (hent_of hL) hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have sv₂ : Spill.Saved s₂.mem base s.gpr p521xs.mulBaseSaved := fun q hq => by
    have := saved_atS q hq
    refine (U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap := hW w hw
    omega_using [ap, this]
  have rdi₂ : s₂.gpr .rdi = base := by rw [K₂.gpr _ (by decide), g₁ _ (by decide), hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi p521xs.mulBaseSaved s.gpr s₂ (by decide) (fun q hq => ?_) (by rw [rdi₂]; exact sv₂))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₂, K₂.wr, wr₁]
    have := saved_atS q hq
    exact (hs.wr.append _).inRegions (Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this]))
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂.rd, rd₁], by rw [wrs, K₂.wr, wr₁]⟩, by rw [ms]; exact U₁.trans U₂, by rw [ms]; exact modP_of hc M₂.val, by rw [ms]; exact L₂, fun h h' => ?_⟩
  · by_cases h : r ∈ p521xs.mulBaseSaved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂.gpr r hr, g₁ r (by rintro rfl; exact hr (by decide))]
  · have := R₂ h h'
    rw [← ms, ← tm9 (s := s') n9S, ← tm9 (s := s') n9S, ← tm9 (s := s') n9S] at this
    exact this


/-- `vg_p521_mul_base_pub_ifma` from any state with the constants, its table at `VG_P521_HCOMB6` and the scalar at `K`:
`[k]G` at `R`, below `p`, writing only `mbWS`. -/
theorem mulBasePubIfma_ok (hI : InvSounds) (hII : InvSoundsI) (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    {base : Addr} {s : State} {g : Reg → BitVec 64} (hs : Scr s base wide) (hF : Fixed p521xs base g s.mem)
    (hTM : TblMem s (s.syms "VG_P521_HCOMB6") (p521xs.combWords p521h.d))
    (hout : ∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
      wide ≤ ofs base (s.syms "VG_P521_HCOMB6" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {k : Nat} (hkv : wordsVal s.mem base 2296 9 = k) :
    WP isa mulBasePubP521Ifma.inline s fun s' => KeepRegs (powClob p521xs.n) s s' ∧ Unch base mbWS s.mem s'.mem ∧
      ModOkW p521xs.MP' size p521xs.C.p s'.mem base ∧
      (∀ x ∈ [p521xs.sl RX, p521xs.sl RY, p521xs.sl RZ], wordsVal s'.mem base x p521xs.n < p521xs.C.p) ∧
      (0 < k → k < p521xs.C.n → Rep p521xs.C (tmv p521xs.C p521xs.n base s' (p521xs.sl RX))
        (tmv p521xs.C p521xs.n base s' (p521xs.sl RY)) (tmv p521xs.C p521xs.n base s' (p521xs.sl RZ))
        (mul k (G p521xs.C))) :=
  have hT6 := Proof.P521.hcomb6Ok hL
  mulBaseWith_ok (by decide) hI hII hL hs hF hTM hout hkv fun _ hs₁ _ hM hT hent hk =>
    VG.Proof.Fe48.X86_64.P521.HComb.combPub_ok ⟨rfl, rfl, rfl⟩ hs₁ hM hT hL (p521xs_ok hI hII).am3 hO hT6.onP
      (fun h => by unfold ptN at h; cases h) hT6.dbl hT6.ord hent hk

end VG.Proof.Ecdsa.X86_64.P521
