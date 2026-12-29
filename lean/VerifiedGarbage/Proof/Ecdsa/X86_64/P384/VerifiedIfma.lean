module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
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
import VerifiedGarbage.Proof.Ecdh.X86_64.MulJ4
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

/-- The words of the comb's constants (`VG_P384_COMB_IFMA`). -/
abbrev p384cW : List (BitVec 64) := Impl.Fe48.X86_64.P384Half.cwords

theorem p384cW_length : p384cW.length = 69 := VG.Proof.Fe48.X86_64.P384Half.cwords_len

theorem p384xs_combConsts : p384xs.combConsts = [("VG_P384_HCOMB64", p384x8W), ("VG_P384_COMB_IFMA", p384cW)] := rfl

theorem p384x8W_length : p384x8W.length = 6144 := VG.Proof.Fe48.X86_64.P384.Comb8.words_len

/-- The comb's tables and constants at their statics, held, not wrapping around, and apart from the regions `wr`. -/
def TblHeld8 (s : State) (wr : List Region) : Prop :=
  ((∀ i < p384x8W.length, s.mem.readW (s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0) ∧
    ∀ i < p384cW.length, s.mem.readW (s.syms "VG_P384_COMB_IFMA" + BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0) ∧
  ((s.syms "VG_P384_HCOMB64").toNat + 8 * p384x8W.length ≤ 2 ^ 64 ∧
    ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩ r) ∧
  (s.syms "VG_P384_COMB_IFMA").toNat + 8 * p384cW.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩ r

/-- `TblHeld8`, as the facts of the curve's constants. -/
theorem TblHeld8.tbls {s : State} {wr wr' : List Region} (h : TblHeld8 s wr) (hs : ∀ r ∈ wr', r ∈ wr) : TblsHeld p384xs s wr' := by
  obtain ⟨⟨held, heldC⟩, ⟨fit, hdw⟩, fitC, hdwC⟩ := h
  rw [TblsHeld, p384xs_combConsts, Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_nil]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact held
    · exact heldC
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨fit, fun r hr => hdw r (hs r hr)⟩
    · exact ⟨fitC, fun r hr => hdwC r (hs r hr)⟩

/-- `signX86_64` with the comb's tables and constants at the statics `VG_P384_HCOMB64` and `VG_P384_COMB_IFMA`: the contract of
`vg_ecdsa_p384_sign_k_ifma` (`p384xs`). -/
def signX86_64S8 : Contract X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, 96⟩
    let d : Region := ⟨s.gpr .rsi, 48⟩
    let digest : Region := ⟨s.gpr .rdx, 48⟩
    let k : Region := ⟨s.gpr .rcx, 48⟩
    let scratch : Region := ⟨s.gpr .r8, 6784⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [d, digest, k, ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩, ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ out.Disjoint d ∧ out.Disjoint digest ∧ out.Disjoint k ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      ret.Disjoint out ∧ ret.Disjoint scratch ∧
      (s.gpr .rdi).toNat + 96 ≤ 2 ^ 64 ∧ (s.gpr .r8).toNat + 6784 ≤ 2 ^ 64 ∧ TblHeld8 s [out, scratch, ret]
  post := signX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.syms "VG_P384_HCOMB64" = s₂.syms "VG_P384_HCOMB64" ∧ s₁.syms "VG_P384_COMB_IFMA" = s₂.syms "VG_P384_COMB_IFMA"

/-- The memory of the contracts' witnesses: the tables at `0x100000`, the constants at `0x200000`. -/
@[irreducible] def satMem8 : Mem := constMem2 0x100000 p384x8W 0x200000 p384cW

theorem satMem8_held : ∀ i < p384x8W.length,
    satMem8.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0 := by
  unfold satMem8
  exact constMem2_held₁ _ _ _ _ (by rw [p384x8W_length]; decide) (by rw [p384cW_length]; decide)

theorem satMem8_heldC : ∀ i < p384cW.length,
    satMem8.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0 := by
  unfold satMem8
  exact constMem2_held₂ _ _ _ _ (by rw [p384cW_length]; decide)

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

theorem preXS_of {s : State} (h : signX86_64S8.pre s) : Pre p384xs s 6784 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, ht⟩ := h
  exact ⟨by rw [h1, p384xs_combConsts, show p384xs.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13,
    ht.tbls fun r hr => by rw [h2] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]⟩

/-- What `vg_p384_mul_base_ifma` changes: where it keeps the callee-saved registers and its callers' slots
(`stashP384Ifma`), and what the comb writes but for those slots, which it restores. -/
abbrev mbW8 : List (Nat × Nat) := [(640, 432), (1088, 464), (1696, 480), (2224, 4560)]

theorem fixed_mbW8 : FixedOk p384xs mbW8 := by unfold FixedOk; decide

theorem saved_atS : ∀ q ∈ mulBaseSavedP384Ifma, 640 ≤ q.2 ∧ q.2 + 8 ≤ 688 := by decide

theorem n6S : p384xs.n = 6 := rfl

/-- Two copies in a row. -/
theorem copy2_ok {base : Addr} {s : State} (hs : Scr s base size) {n o a n' o' a' : Nat}
    (h1 : o + 8 * n ≤ size ∧ a + 8 * n ≤ size ∧ (o + 8 * n ≤ a ∨ a + 8 * n ≤ o))
    (h2 : o' + 8 * n' ≤ size ∧ a' + 8 * n' ≤ size ∧ (o' + 8 * n' ≤ a' ∨ a' + 8 * n' ≤ o'))
    (h3 : (o + 8 * n ≤ a' ∨ a' + 8 * n' ≤ o) ∧ (o + 8 * n ≤ o' ∨ o' + 8 * n' ≤ o)) :
    WP isa (.block (copy n o a ++ copy n' o' a')) s fun t =>
      wordsVal t.mem base o n = wordsVal s.mem base a n ∧ wordsVal t.mem base o' n' = wordsVal s.mem base a' n' ∧
      KeepRegs [.rax] s t ∧ Unch base [(o, 8 * n), (o', 8 * n')] s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (copy_ok n hs h1.1 h1.2.1 (h1.2.2.imp_left fun h => by omega)) fun u ⟨e₁, k₁, O₁⟩ => ?_
  refine WP.mono (copy_ok n' (hs.of_keepRegs k₁ (by decide)) h2.1 h2.2.1 (h2.2.2.imp_left fun h => by omega)) fun t ⟨e₂, k₂, O₂⟩ => ?_
  exact ⟨(O₂.wordsVal h3.2 (by omega)).trans e₁, e₂.trans (O₁.wordsVal h3.1.symm (by omega)), k₁.trans k₂, O₁.unch.trans O₂.unch⟩

/-- `vg_p384_mul_base_ifma` from any state with the constants, its tables at `VG_P384_HCOMB64` and `VG_P384_COMB_IFMA` and
the scalar at `K`: `[k]G` at `R`, below `p`, changing only `mbW8`. -/
theorem mulBaseIfma_ok (hc : BaseCfgOk p384xs) (hL : Law Spec.P384.curve) {base : Addr} {s : State}
    {g : Reg → BitVec 64} (hs : Scr s base size) (hF : Fixed p384xs base g s.mem)
    (hTM : TblMem s (s.syms "VG_P384_HCOMB64") p384x8W)
    (hout : ∀ i < p384x8W.length, ∀ b < 8,
      size ≤ ofs base (s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {kb : Addr} (hC : VG.Proof.Fe48.X86_64.P384Half.CTab base kb s)
    {k : Nat} (hkv : wordsVal s.mem base 1552 6 = k) :
    WP isa mulBaseP384Ifma.inlineAll s fun s' => KeepRegs (powClob p384xs.n) s s' ∧ Unch base mbW8 s.mem s'.mem ∧
      ModOkW p384xs.MP' size p384xs.C.p s'.mem base ∧
      (∀ x ∈ [p384xs.sl RX, p384xs.sl RY, p384xs.sl RZ], wordsVal s'.mem base x p384xs.n < p384xs.C.p) ∧
      (0 < k → k < p384xs.C.n → Rep p384xs.C (tmv p384xs.C p384xs.n base s' (p384xs.sl RX))
        (tmv p384xs.C p384xs.n base s' (p384xs.sl RY)) (tmv p384xs.C p384xs.n base s' (p384xs.sl RZ))
        (mul k (G p384xs.C))) := by
  have hn := hs.nowrap
  have hsz : size = 6784 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi mulBaseSavedP384Ifma ++ [.movqR .rsi .xmm10]))
    (.seq (.block (copy 18 928 1552 ++ copy 6 688 2176)) (.seq (Impl.Fe48.X86_64.P384Half.comb p384xs.MP').inlineAll
    (.seq (.block (copy 18 1552 928 ++ copy 6 2176 688)) (.block (Spill.restoreCode .rdi mulBaseSavedP384Ifma)))))) s _
  refine WP.seq (WP.mono_syms (Spill.save_park_ok .rdi mulBaseSavedP384Ifma .rsi .xmm10 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atS q hq
    exact hs.wr.inRegions (Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this]))
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(640, 48)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atS q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr mulBaseSavedP384Ifma := m₁ ▸ Spill.saveMem_saved _ _ _ _ (by decide)
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁ _ (by decide)]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  refine WP.seq (WP.mono_syms (copy2_ok hs₁ (by decide) (by decide) (by decide)) fun s₂ ⟨a₂, b₂, k₂, U₂⟩ sy₂ => ?_)
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have U₁₂ := U₁.trans U₂
  have F₂ := hF.unch hc.n10 hn (by unfold FixedOk; decide) U₁₂
  have hTM₂ := hTM.of_unch (s' := s₂) (by rw [k₂.rd, k₂.wr, rd₁, wr₁]) U₁₂ (by decide) hout
  have hC₂ := hC.of_unch (t := s₂) (sy₂.trans sy₁) (by rw [k₂.rd, rd₁]) U₁₂ (by decide)
  have hk : wordsVal s₂.mem base 1552 6 = k := (U₁₂.wordsVal (by decide) (by decide)).trans hkv
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P384Half.comb_ok ⟨rfl, rfl, rfl⟩ (by kernel_rfl) hs₂ (modP_of hc F₂.mp)
    ⟨by rw [sy₂, sy₁], hTM₂, hout⟩ hC₂ hL hk) fun s₃ ⟨K₃, U₃, M₃, L₃, R₃⟩ sy₃ => ?_)
  have hs₃ : Scr s₃ base size := hs₂.of_keepRegs K₃ (by decide)
  refine WP.seq (WP.mono_syms (copy2_ok hs₃ (by decide) (by decide) (by decide)) fun s₄ ⟨a₄, b₄, k₄, U₄⟩ sy₄ => ?_)
  have hs₄ := hs₃.of_keepRegs k₄ (by decide)
  have eA : wordsVal s₄.mem base 1552 18 = wordsVal s.mem base 1552 18 :=
    a₄.trans ((U₃.wordsVal (by decide) (by decide)).trans (a₂.trans (U₁.wordsVal (by decide) (by decide))))
  have eB : wordsVal s₄.mem base 2176 6 = wordsVal s.mem base 2176 6 :=
    b₄.trans ((U₃.wordsVal (by decide) (by decide)).trans (b₂.trans (U₁.wordsVal (by decide) (by decide))))
  have U : Unch base mbW8 s.mem s₄.mem := fun x hx => by
    simp only [mbW8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    by_cases h1 : 1552 ≤ ofs base x ∧ ofs base x < 1696
    · exact Ecdh.X86_64.byte_of_wordsVal eA h1.1 h1.2
    by_cases h2 : 2176 ≤ ofs base x ∧ ofs base x < 2224
    · exact Ecdh.X86_64.byte_of_wordsVal eB h2.1 h2.2
    refine ((U₁₂.trans U₃).trans U₄) x ?_
    simp only [fW8, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  have sv₄ : Spill.Saved s₄.mem base s.gpr mulBaseSavedP384Ifma := fun q hq => by
    have := saved_atS q hq
    refine (((U₂.trans U₃).trans U₄).word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap : 688 ≤ w.1 := (by decide : ∀ w ∈ ([(928, 8 * 18), (688, 8 * 6)] ++ fW8) ++ [(1552, 8 * 18), (2176, 8 * 6)], 688 ≤ w.1) w hw
    omega_using [ap, this]
  have low : ∀ x ∈ [736, 784, 832], wordsVal s₄.mem base x 6 = wordsVal s₃.mem base x 6 := fun x hx =>
    U₄.wordsVal (by revert x; decide) (by revert x; decide)
  have rdi₄ : s₄.gpr .rdi = base := hs₄.rdi
  refine WP.mono_syms (Spill.restore_ok .rdi mulBaseSavedP384Ifma s.gpr s₄ (by decide) (fun q hq => ?_) (by rw [rdi₄]; exact sv₄))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₄]
    have := saved_atS q hq
    exact (hs₄.wr.append _).inRegions (Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this]))
  refine ⟨⟨fun r hr => ?_, by rw [rds, k₄.rd, K₃.rd, k₂.rd, rd₁], by rw [wrs, k₄.wr, K₃.wr, k₂.wr, wr₁]⟩, by rw [ms]; exact U,
    by rw [ms]; exact modP_of hc ((U₄.wordsVal (by decide) (by decide)).trans M₃.val), by rw [ms]; exact fun x hx => (low x hx).symm ▸ L₃ x hx, fun h h' => ?_⟩
  · have hra : r ∉ [Reg.rax] := fun h => hr (by rw [List.mem_singleton.mp h]; decide)
    by_cases h : r ∈ mulBaseSavedP384Ifma.map Prod.fst
    · exact gs r h
    · rw [go r h, k₄.gpr r hra, K₃.gpr r hr, k₂.gpr r hra, g₁ r (by rintro rfl; exact hr (by decide))]
  · have e (x : Nat) (hx : x ∈ [736, 784, 832]) : tmv p384xs.C p384xs.n base s' x = VG.Proof.Fe48.X86_64.P384.Comb.tm base s₃.mem x := by
      exact (tm6 (s := s') n6S).trans (by unfold VG.Proof.Fe48.X86_64.P384.Comb.tm; rw [ms, low x hx])
    rw [e _ (by decide), e _ (by decide), e _ (by decide)]
    exact R₃ h h'

/-- The comb's constants, from the facts the calling convention gives at `s₀`. -/
theorem ctab_of {c : Cfg} (hm : ("VG_P384_COMB_IFMA", p384cW) ∈ c.combConsts) {s₀ s : State} {base : Addr} {S : Nat} (hS : size ≤ S)
    (ht : TblsHeld c s₀ s₀.wr) (hsc : Begins s₀.wr base S)
    (hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd) (hu : Unch base [(0, S)] s₀.mem s.mem)
    (hy : s.syms = s₀.syms) : VG.Proof.Fe48.X86_64.P384Half.CTab base (s.syms "VG_P384_COMB_IFMA") s := by
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem hm ht hsc hrd hu
  rw [← hy] at hTM hout
  exact .of_tbl (hrd _ (by unfold Abi.constRegions; exact List.mem_map.mpr ⟨_, hm, by rw [hy]⟩)) hTM
    fun i hi b hb => Nat.le_trans hS (hout i hi b hb)

theorem mulBaseIfma_gMul (hI : InvSounds) (hII : InvSoundsI) (hL : Law Spec.P384.curve) :
    GMul p384xs true mulBaseP384Ifma.inlineAll mbW8 6784 := by
  have hc := (p384xs_ok hI hII).toBaseCfgOk
  refine ⟨by decide, fixed_mbW8, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  have hw : Begins s₀.wr (s₀.gpr .r8) size := .of_mem (by rw [hp.wr]; simp [size])
  have hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) p384xs.combConsts, r ∈ s.rd := fun r hr => by rw [hS.rd, hp.rd]; simp [hr]
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem (c := p384xs) (sym := "VG_P384_HCOMB64") (ws := p384x8W)
    (by rw [p384xs_combConsts]; simp) hp.tbls hw hrd hS.unch
  rw [← hS.syms] at hTM hout
  exact mulBaseIfma_ok hc hL hS.scr hS.fixed hTM hout (ctab_of (by rw [p384xs_combConsts]; simp) (Nat.le_refl _) hp.tbls hw hrd hS.unch hS.syms) hS.k

/-- The output is apart from the calls' return addresses. -/
theorem post_patchS8 (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64S8.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 3) s) (hp : signX86_64S8.post s b) :
    signX86_64S8.post s (b.patch (holeN (s.gpr .rsp) 3) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64S8, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

theorem sign_checks_ifma : signP384Ifma.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_ifma : signP384Ifma.InlineOkN 3 = true := Code.inlineOkN_of_B sign_checks_ifma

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
    exact Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks_ifma))
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks_ifma)))) he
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
  refine VG.Taint.constantTime (A := taintSym ["VG_P384_HCOMB64", "VG_P384_COMB_IFMA"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy, hsyC⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact hsy
      · exact hsyC⟩

theorem signS_inlineOk_ifma : signP384IfmaS.InlineOkN 3 = true := by lit_decide

/-- `sign_call_x86` with AVX512_IFMA. -/
theorem sign_call_x86_ifma (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) (s : State) (hs : signX86_64S8.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP384IfmaS s t s' ∧ abiPreserved s s' ∧ signX86_64S8.post s s' :=
  ok_of_inlineAll (k := signX86_64S8) signS_inlineOk_ifma (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86_ifma hL hO hI hII s hs
      ⟨t, s', Proof.P384.X86_64.Shared.same signP384Ifma "vg_ecdsa_p384_sign_k_ifma" _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patchS8 s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP384Ifma` is. -/
theorem signS_ct_ifma (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) : ConstantTime isa (signX86_64S8.clearN 3).pre signX86_64S8.pub signP384IfmaS :=
  ConstantTime.outlined sign_inlineOk_ifma signS_inlineOk_ifma (Proof.P384.X86_64.Shared.same signP384Ifma "vg_ecdsa_p384_sign_k_ifma") (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86_ifma hL hO hI hII s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct_ifma _ _ _ _ _ _ h₁.1 h₂.1

end VG.Proof.Ecdsa.X86_64.P384

