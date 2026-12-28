module

public import VerifiedGarbage.Proof.P384.X86_64.Shared
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb8
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HalfComb
import VerifiedGarbage.Proof.P384.HCombK1
import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.Weierstrass.CombCheckFast
import VerifiedGarbage.Impl.P384.CombTable7
import VerifiedGarbage.Spec.P384
import VerifiedGarbage.Proof.P384.Comb7Shape
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-384 on x86-64 with AVX512_IFMA: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the comb in vectors, between saving and restoring the
callee-saved registers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P384 (Cv)
open VG.Impl.Fe48.X86_64.P384 (rInv)
open VG.Proof.Fe48.X86_64.Comb (words_eq)
open VG.Proof.Weierstrass.OddComb (Hyp)
open VG.Proof.Fe48.X86_64.P384.Comb (MP tm Tab fW comb_ok rho rho_mul)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-- The tables' entries. -/
def xy (j e : Nat) : Fin p × Fin p := (Fin.ofNat p (combAt Impl.P384.p384Comb7 j e).1, Fin.ofNat p (combAt Impl.P384.p384Comb7 j e).2)

theorem tbl_at {m : Mem} {T : Addr} (a b : Nat) : wordsVal m (T + BitVec.ofNat 64 a) b 6 = wordsVal m T (a + b) 6 :=
  words_eq 6 b (a + b) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

theorem mont_xy {R : Nat} (hR : UnitMod p R) (hi : rInv * R % p = 1 % p) (hp : 0 < p) {a b X Y : Nat} (ex : X = a * R % p) (ey : Y = b * R % p) :
    (X < p ∧ Y < p) ∧ (Fin.ofNat p a, Fin.ofNat p b) = (Fin.ofNat p X * rho, Fin.ofNat p Y * rho) := by
  subst ex ey
  rw [← rho_mul hR hi, ← rho_mul hR hi, toM_mont hR, toM_mont hR]
  exact ⟨⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩, rfl⟩

theorem tab_of {base T : Addr} {s : State} (hs : s.syms "VG_P384_COMB" = T) (hp : p % 2 = 1) (hl : p < 2 ^ (64 * 6)) (hT : TblMem s T (tcombWords 6 (2 ^ (64 * 6)) p Impl.P384.p384Comb7))
    (hlen : (tcombWords 6 (2 ^ (64 * 6)) p Impl.P384.p384Comb7).length = 42240)
    (hout : ∀ i < (tcombWords 6 (2 ^ (64 * 6)) p Impl.P384.p384Comb7).length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) : Tab base T xy s := by
  rw [hlen] at hout
  refine ⟨hs, by have := hT.rd; rw [hlen] at this; exact this, fun i hi => ?_, fun j hj e he => ?_⟩
  · have := hout (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    exact this
  · have hx : ∀ x, x * 2 ^ (64 * 6) % p < p := fun x => Nat.mod_lt _ (by omega_using [hp])
    obtain ⟨ex, ey⟩ := tbl_entry hT p384_tbl_len p384_tbl_lenH hj he (Nat.lt_trans (hx _) hl) (Nat.lt_trans (hx _) hl)
    rw [tbl_at, show j * (16 * 6 * 64) + 16 * 6 * e = 6144 * j + 96 * e by omega_using []] at ex
    rw [tbl_at, show j * (16 * 6 * 64) + (16 * 6 * e + 8 * 6) = 6144 * j + 96 * e + 48 by omega_using []] at ey
    have hR := unitMod_pow_two hp (64 * 6)
    have hi : rInv * 2 ^ (64 * 6) % p = 1 % p := by decide +kernel
    have h0 : 0 < p := by omega_using [hp]
    clear hx hl
    generalize 2 ^ (64 * 6) = R at ex ey hR hi ⊢
    exact (mont_xy hR hi h0 ex ey).2

theorem booth_384 (hL : Law Cv) : BoothOk Cv 7 55 (2 ^ (64 * 6)) := Proof.P384.booth (J := 55) (k := 6) hL rfl rfl

theorem hyp_of (hL : Law Cv) (hT : CombOkW Cv 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start) (ha : AM3 Cv) {k : Nat} (h : k % 2 = 1) (hk : k < 2 ^ (64 * 6)) :
    Hyp Cv 55 (2 ^ (64 * 6)) xy k where
  law := hL
  am3 := ha
  gen := Proof.P384.onCurve_G
  booth := booth_384 hL
  ord := ⟨383, by decide, by decide +kernel⟩
  odd := h
  lt := hk
  rep j hj e he := by
    rw [combPtW]
    have := hT.entry j hj e he
    rw [this]
    exact rep_affine' hL _ _

/-- What `vg_p384_mul_base_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW : List (Nat × Nat) := (1456, 48) :: fW

theorem fixed_mbW : FixedOk p384x mbW := by unfold FixedOk; decide

theorem p_lt6 {n m : Nat} (hn : n = 6) (hm : m = p) (h : m < 2 ^ (64 * n)) : p < 2 ^ (64 * 6) := by
  subst hn hm; exact h

theorem n6 : p384x.n = 6 := rfl
theorem cp : p384x.C.p = p := rfl

theorem tm6 {n : Nat} (hn : n = 6) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

theorem saved_at : ∀ q ∈ p384x.mulBaseSaved, 1456 ≤ q.2 ∧ q.2 + 8 ≤ 1504 := by decide

/-! ## The comb of eight lanes (`p384xs`) -/

open VG.Proof.Fe48.X86_64.P384.Comb8 (Tab8 fW8)

theorem p384xs_C : p384xs.C = p384.C := rfl
theorem p384xs_n : p384xs.n = p384.n := rfl

/-- The words of the comb's tables (`VG_P384_HCOMB64`). -/
abbrev p384x8W : List (BitVec 64) := Impl.Fe48.X86_64.P384.Comb8.words

theorem p384xs_combConsts : p384xs.combConsts = [("VG_P384_HCOMB64", p384x8W)] := rfl

theorem p384x8W_length : p384x8W.length = 6144 := VG.Proof.Fe48.X86_64.P384.Comb8.words_len

/-- The comb's tables at the static `VG_P384_HCOMB64`, held, not wrapping around, and apart from the regions `wr`. -/
def TblHeld8 (s : State) (wr : List Region) : Prop :=
  (∀ i < p384x8W.length, s.mem.readW (s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0) ∧
  (s.syms "VG_P384_HCOMB64").toNat + 8 * p384x8W.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩ r

/-- `signX86_64` with the comb's tables at the static `VG_P384_HCOMB64`: the contract of
`vg_ecdsa_p384_sign_k_ifma` (`p384xs`). -/
def signX86_64S8 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 96⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let digest : Region := ⟨s.gpr .rdx, 48⟩
    let k : Region := ⟨s.gpr .rcx, 48⟩
    let scratch : Region := ⟨s.gpr .r8, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeld8 s [out, scratch, ret]
  post := signX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P384_HCOMB64" = s₂.syms "VG_P384_HCOMB64"

/-- The memory of the contracts' witnesses: the tables at `0x100000`. -/
@[irreducible] def satMem8 : Mem := constMem 0x100000 p384x8W

theorem satMem8_held : ∀ i < p384x8W.length,
    satMem8.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0 := by
  unfold satMem8
  exact constMem_held _ _ (by rw [p384x8W_length]; omega_using [])

theorem p384xs_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p384xs where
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
  sh := by rw [show p384xs.sh = p384.sh from rfl, p384_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ Proof.P384.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384xs.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  invI _ := ⟨Or.inl rfl, @hII _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    @hII _ p384xs.C.n_ne_zero Proof.P384.n_prime⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem preXS_of {s : State} (h : signX86_64S8.pre s) : Pre p384xs s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384xs_combConsts, show p384xs.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p384xs_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- What `vg_p384_mul_base_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW8 : List (Nat × Nat) := (1456, 48) :: fW8

theorem fixed_mbW8 : FixedOk p384xs mbW8 := by unfold FixedOk; decide

theorem saved_atS : ∀ q ∈ p384xs.mulBaseSaved, 1456 ≤ q.2 ∧ q.2 + 8 ≤ 1504 := by decide

theorem n6S : p384xs.n = 6 := rfl

/-- `vg_p384_mul_base_ifma` from any state with the constants, its table at `VG_P384_HCOMB64` and the scalar at `K`:
`[k]G` at `R`, below `p`, writing only `mbW8`. -/
theorem mulBaseIfma_ok (hc : BaseCfgOk p384xs) (hL : Law Spec.P384.curve) {base : Addr} {s : State}
    {g : Reg → BitVec 64} (hs : Scr s base size) (hF : Fixed p384xs base g s.mem)
    (hTM : TblMem s (s.syms "VG_P384_HCOMB64") p384x8W)
    (hout : ∀ i < p384x8W.length, ∀ b < 8,
      size ≤ ofs base (s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {k : Nat} (hkv : wordsVal s.mem base 1552 6 = k) :
    WP isa mulBaseP384Ifma.inlineAll s fun s' => KeepRegs (powClob p384xs.n) s s' ∧ Unch base mbW8 s.mem s'.mem ∧
      ModOkW p384xs.MP' size p384xs.C.p s'.mem base ∧
      (∀ x ∈ [p384xs.sl RX, p384xs.sl RY, p384xs.sl RZ], wordsVal s'.mem base x p384xs.n < p384xs.C.p) ∧
      (0 < k → k < p384xs.C.n → Rep p384xs.C (tmv p384xs.C p384xs.n base s' (p384xs.sl RX))
        (tmv p384xs.C p384xs.n base s' (p384xs.sl RY)) (tmv p384xs.C p384xs.n base s' (p384xs.sl RZ))
        (mul k (G p384xs.C))) := by
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi p384xs.mulBaseSaved ++ [.movqR .rsi .xmm10])) (.seq (Impl.Fe48.X86_64.P384Half.comb p384xs.MP').inlineAll
    (.block (Spill.restoreCode .rdi p384xs.mulBaseSaved)))) s _
  refine WP.seq (WP.mono_syms (Spill.save_park_ok .rdi p384xs.mulBaseSaved .rsi .xmm10 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atS q hq
    exact ⟨_, hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(1456, 48)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atS q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr p384xs.mulBaseSaved := m₁ ▸ Spill.saveMem_saved _ _ _ _ (mulBaseSaved_spill hc (by decide))
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁ _ (by decide)]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hF.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hk : wordsVal s₁.mem base 1552 6 = k := (U₁.wordsVal (by decide) (by decide)).trans hkv
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P384Half.comb_ok ⟨rfl, rfl, rfl⟩ (by kernel_rfl) hs₁ (modP_of hc F₁.mp) ⟨by rw [sy₁], hTM₁, hout⟩ hL hk)
    fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have hs₂ : Scr s₂ base size := hs₁.of_keepRegs K₂ (by decide)
  have U₁₂ : Unch base mbW8 s.mem s₂.mem := (U₁.trans U₂).cover (by decide)
  have sv₂ : Spill.Saved s₂.mem base s.gpr p384xs.mulBaseSaved := fun q hq => by
    have := saved_atS q hq
    refine (U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap : 1504 ≤ w.1 ∨ w.1 + w.2 ≤ 1456 := (by decide : ∀ w ∈ fW8, 1504 ≤ w.1 ∨ w.1 + w.2 ≤ 1456) w hw
    omega_using [ap, this]
  have rdi₂ : s₂.gpr .rdi = base := hs₂.rdi
  refine WP.mono_syms (Spill.restore_ok .rdi p384xs.mulBaseSaved s.gpr s₂ (by decide) (fun q hq => ?_) (by rw [rdi₂]; exact sv₂))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₂, K₂.wr, wr₁]
    have := saved_atS q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂.rd, rd₁], by rw [wrs, K₂.wr, wr₁]⟩, by rw [ms]; exact U₁₂,
    by rw [ms]; exact M₂, by rw [ms]; exact L₂, fun h h' => ?_⟩
  · by_cases h : r ∈ p384xs.mulBaseSaved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂.gpr r hr, g₁ r (by rintro rfl; exact hr (by decide))]
  · have e (x : Nat) : tmv p384xs.C p384xs.n base s' x = VG.Proof.Fe48.X86_64.P384.Comb.tm base s₂.mem x := by
      exact (tm6 (s := s') n6S).trans (by unfold VG.Proof.Fe48.X86_64.P384.Comb.tm; rw [ms])
    rw [e, e, e]
    exact R₂ h h'

theorem mulBaseIfma_gMul (hI : InvSounds) (hII : InvSoundsI) (hL : Law Spec.P384.curve) :
    GMul p384xs true mulBaseP384Ifma.inlineAll mbW8 := by
  have hc := (p384xs_ok hI hII).toBaseCfgOk
  refine ⟨fixed_mbW8, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem (c := p384xs) (sym := "VG_P384_HCOMB64") (ws := p384x8W)
    (by rw [p384xs_combConsts]; exact List.mem_singleton_self _) hp.tbls (by rw [hp.wr]; simp)
    (fun r hr => by rw [hS.rd, hp.rd]; simp [hr]) hS.unch
  rw [← hS.syms] at hTM hout
  exact mulBaseIfma_ok hc hL hS.scr hS.fixed hTM hout hS.k

/-- The output is apart from the calls' return addresses. -/
theorem post_patchS8 (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64S8.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64S8.post s b) :
    signX86_64S8.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64S8, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_ifma : signP384Ifma.InlineOkN 3 = true := by lit_decide

theorem sign_inlineAll_ifma : (signP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = signP p384xs mulBaseP384Ifma.inlineAll := by kernel_rfl

private theorem sign_parkP_ifma : parkP (signP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

private theorem sign_tailXP_ifma : tailXP (signP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = true := by lit_decide

theorem sign_x86_ifma (hL : Law Spec.P384.curve) (_hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) (s : State)
    (hs : signX86_64S8.pre s) :
    ∃ t s', Exec isa signP384Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64S8.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okV (p384xs_ok hI hII).toBaseCfgOk hL (mulBaseIfma_gMul hI hII hL)
    (by have h := sign_parkP_ifma; rw [sign_inlineAll_ifma] at h; exact h)
    (by have h := sign_tailXP_ifma; rw [sign_inlineAll_ifma] at h; exact h) (preXS_of hs)
  replace he := SameRuns.of_joinCallsTo sign_inlineAll_ifma _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_ifma
  have hmx : signP384Ifma.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (by lit_decide))) he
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

theorem sign_ct_ifma : ConstantTime isa signX86_64S8.pre signX86_64S8.pub signP384Ifma := by
  refine VG.Taint.constantTime (A := taintSym ["VG_P384_HCOMB64"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem signS_inlineOk_ifma : signP384IfmaS.InlineOkN 3 = true := by lit_decide

theorem sign_dead_ifma : Proof.P384.X86_64.Shared.Dead signP384Ifma "vg_ecdsa_p384_sign_k_ifma" := by lit_decide

/-- `sign_call_x86` with AVX512_IFMA. -/
theorem sign_call_x86_ifma (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) (s : State) (hs : signX86_64S8.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP384IfmaS s t s' ∧ abiPreserved s s' ∧ signX86_64S8.post s s' :=
  ok_of_inlineAll (k := signX86_64S8) signS_inlineOk_ifma (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86_ifma hL hO hI hII s hs
      ⟨t, s', Proof.P384.X86_64.Shared.same sign_dead_ifma _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patchS8 s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP384Ifma` is. -/
theorem signS_ct_ifma (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) : ConstantTime isa (signX86_64S8.clearN 3).pre signX86_64S8.pub signP384IfmaS :=
  ConstantTime.outlined sign_inlineOk_ifma signS_inlineOk_ifma (Proof.P384.X86_64.Shared.same sign_dead_ifma) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86_ifma hL hO hI hII s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct_ifma _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64.P384

