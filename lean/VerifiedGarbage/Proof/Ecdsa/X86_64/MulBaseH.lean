module

-- separate module: the signed comb's `vg_<curve>_mul_base`, a long proof that builds alongside the other
-- proofs `MulFn` imports (the Booth comb's, the ladder's) rather than after them, in `MulFn` itself.

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Window
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.Stages
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Mont.X86_64.WideOps
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# `vg_<curve>_mul_base` by the signed comb on x86-64

`Cfg.mulBaseH h` (`Impl/Ecdsa/X86_64.lean`): `k + c₀` into `DX` (`n + 1`
words, `DX`'s slot and `DY`'s), the table of the bits of its low `n` words,
`b R mod p` in `EM`, the signed comb with XYZZ additions
(`TCombCfg.combHJ`, `combHJ_ok`) and the results it cannot give
(`Cfg.hfixOne`). The comb's mixed additions are safe, with two rounds, but
at the last for the scalars whose last digit `d` has `n ∣ k - d`
(`hsafe2`, from `Proof/Weierstrass/HambSafeTwo.lean`), which the curve's facts
(`HCombJFacts`) list in `h.fix`, each with its `[k]G`: `mulBaseHJ_ok`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-! ## The comb's mixed additions, for two rounds -/

/-- With two rounds, every mixed addition of the comb is safe (`HSafe`) where
the last is: where `n ∤ hHi 0 - 2 d` for the last digit `d`. -/
theorem hsafe2 {C : Curve} {B t nc st : Nat} (h2 : st = 2) (ht : 1 ≤ t) (hnc : 1 ≤ nc)
    (hn : 2 ^ (nc * t * st) < 2 * C.n) (hodd : C.n % 2 = 1) :
    HSafe C B t st nc (¬ (C.n : Int) ∣ (hHi B t st nc 0 - 2 * hDig B t st 0 0)) := by
  subst h2
  intro g i hi j hj1 hjn hor
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega_using [hi]
  · obtain ⟨a, b⟩ := hamb2_r0 (B := B) ht hn hodd hj1 hjn
    refine ⟨a, fun hd => ?_⟩
    by_cases h2 : 2 ≤ j
    · exact b h2 hd
    · obtain rfl : j = 1 := by omega_using [h2, hj1]
      rw [hamb2_last hnc] at hd
      exact g hd
  · have hj : j < nc := by omega_using [hor]
    obtain ⟨a, b⟩ := hamb2_r1 (B := B) ht hn hj1 hj
    rw [show (1 : Nat) + 1 = 2 from rfl, hHi_top, Int.mul_zero, Int.zero_add]
    exact ⟨a, b⟩

/-- `n ∤ x` from `n ∤ 2 x` for odd `n`... the converse: `n ∣ 2 x` gives `n ∣ x`. -/
theorem dvd_of_dvd_two {n : Nat} (hodd : n % 2 = 1) {x : Int} (h : (n : Int) ∣ 2 * x) : (n : Int) ∣ x := by
  have e : x = ((n + 1) / 2 : Nat) * (2 * x) - (n : Int) * x := by
    have : (((n + 1) / 2 : Nat) : Int) * 2 = (n : Int) + 1 := by omega_using [hodd]
    rw [← Int.mul_assoc, this, Int.add_mul, Int.one_mul]; omega_using []
  rw [e]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

/-- `hHi 0 = 2 k - n` for the bits of `B = k + c₀`, `k < n ≤ 2^N`, `n` odd. -/
theorem hHi_zero_eq {B t s nc n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ (nc * t * s)) (hodd : n % 2 = 1)
    (hN1 : 1 ≤ nc * t * s) (hB : B = k + (2 ^ (nc * t * s) - 1 - n) / 2) :
    hHi B t s nc 0 = 2 * (k : Int) - n := by
  rw [hHi_zero, show (2 : Int) ^ (nc * t * s) = ((2 ^ (nc * t * s) : Nat) : Int) from
    (Int.natCast_pow 2 _).symm]
  have hev : 2 ^ (nc * t * s) = 2 ^ (nc * t * s - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega_using [hN1]
  generalize 2 ^ (nc * t * s - 1) = X at hev
  generalize 2 ^ (nc * t * s) = M at hN hB hev ⊢
  have hM : B < M := by omega_using [hk, hN, hodd, hB]
  rw [Nat.mod_eq_of_lt hM, hB]
  have e0 : 2 * (k + (M - 1 - n) / 2) + 1 + n = 2 * k + M := by omega_using [hk, hN, hodd, hev]
  omega_using [e0]

/-! ## The comb's layout and constants -/

variable {c : Cfg}

theorem hcombN_eqHJ (h : HCombData) : (c.combCfgHJ h).kbytes = (c.combCfgHJ h).w * (c.combCfgHJ h).J := by
  show c.hcombN h.d h.s = h.d.w * (h.s * c.hcombNc h.d h.s)
  rw [Cfg.hcombN, Nat.mul_assoc]

theorem hzw_eqHJ (h : HCombData) : (c.combCfgHJ h).zw = 0 := by
  unfold TCombCfg.zw; rw [← hcombN_eqHJ, Nat.sub_self]

/-- `4 J ≤ 64 n`: the digits read in the table of the scalar's bits. -/
theorem hJ4 {h : HCombData} {P : Point c.C} (hf : HCombJFacts c h P) :
    4 * (h.s * c.hcombNc h.d h.s) ≤ 64 * c.n := by
  have hN := hf.N
  rw [Cfg.hcombN, Nat.mul_assoc] at hN
  exact Nat.le_trans (Nat.mul_le_mul_right _ hf.w.1) hN

theorem combLayHJ {h : HCombData} {P : Point c.C} (hc : BaseCfgOk c) (hf : HCombJFacts c h P) :
    CombLay (c.combCfgHJ h).toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  obtain hJ : (c.combCfgHJ h).toComb.J = h.s * c.hcombNc h.d h.s := by rw [TCombCfg.toComb_J]; rfl
  have hJ4' := hJ4 hf
  obtain hJ1 : 1 ≤ h.s * c.hcombNc h.d h.s :=
    Nat.mul_pos (by rw [hf.s2]; decide) (by have := hf.nc.1; omega_arith)
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [EM, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ]; omega_arith, by rw [hJ]; omega_arith⟩, ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [EM, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ]; show bitsAt c.n 0 + 4 * (h.s * c.hcombNc h.d h.s) ≤ 8192; rw [bitsAt_eq]; omega_arith
  · show bitsAt c.n 0 + 3 < 4096; rw [bitsAt_eq]; omega_arith
  · intro w hw
    rw [show combW (c.combCfgHJ h).toComb = combW (c.combCfg h.d).toComb from rfl, combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT; rw [hJ, show (c.combCfgHJ h).toComb.bits = bitsAt c.n 0 from rfl]
      rcases tmp_apart_bits c (j := 0) (.inl (by decide)) (by decide) (4 * (h.s * c.hcombNc h.d h.s))
        (by omega_arith) with h' | h'
      · exact Or.inr h'
      · exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))

theorem tcombLayHJ {h : HCombData} {P : Point c.C} (hc : BaseCfgOk c) (hf : HCombJFacts c h P) :
    TCombLay (c.combCfgHJ h) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hN := hf.N
  have hw := hf.w
  have hk : (c.combCfgHJ h).kbytes = c.hcombN h.d h.s := rfl
  have hbits : (c.combCfgHJ h).bits = bitsAt c.n 0 := rfl
  have hz := hzw_eqHJ (c := c) h
  have hb := bitsAt_le c h7 (j := 0) (by decide)
  refine ⟨combLayHJ hc hf, ⟨by show 1 ≤ h.d.w; omega_arith, hw.2⟩, Nat.le_of_eq (hcombN_eqHJ h), ?_, ?_, ?_,
    ⟨hn, by show c.n ≤ 14; omega_arith⟩, ?_, ?_⟩
  · rw [hbits, hk, hz]; omega_arith
  · intro w hw
    rw [show combW (c.combCfgHJ h).toComb = combW (c.combCfg h.d).toComb from rfl, combW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [hbits, hk, hz]
    obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
      decide
    by_cases hT : i = TMP
    · subst hT
      rcases tmp_apart_bits c (j := 0) (.inl (by decide)) (by decide) (64 * c.n) (by omega_arith) with h' | h'
      · exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inl (by dsimp only; omega_arith)
    · exact Or.inr (sl_below_bits c (hl i hi) 0 0 (.inl hT))
  · intro x hx
    rw [hbits, hk]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [show combSlots (c.combCfgHJ h).toComb = combSlots (c.combCfg h.d).toComb from rfl,
        combSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [EM, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by decide
      exact Or.inr (sl_below_bits c (this i hi) 0 _ (.inl fun h => by subst h; exact absurd hi (by decide)))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (h.d.w - 1) < 2 ^ 31
    have : 2 ^ (h.d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_arith)
    have : 16 * c.n * 2 ^ (h.d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_arith) this
    omega_arith

/-- The comb's constants. -/
theorem hValsHJ {h : HCombData} {P : Point c.C} (hc : BaseCfgOk c) (hf : HCombJFacts c h P) :
    HVals (c.combCfgHJ h) c.C P (c.hcombNc h.d h.s) h.s h.d.tbl where
  hamb := hf.hamb
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl

theorem tcombWHJ_eq (c : Cfg) (h : HCombData) : tcombW (c.combCfgHJ h) = slW c [RX, RY, RZ, TX, TY, TZ, PT,
    T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + c.hcombN h.d h.s, 8 * (c.combCfgHJ h).zw)] := rfl

/-! ## The scalars the comb cannot give -/

/-- The low `n` words of `n + 1`. -/
theorem wordsVal_low (m : Mem) (base : Addr) (d n : Nat) :
    wordsVal m base d n = wordsVal m base d (n + 1) % 2 ^ (64 * n) := by
  rw [wordsVal_succ_top, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordsVal_lt _ _ _ _)]

/-- What `n + 1` words at `DX` write: `DX`'s slot and `DY`'s. -/
theorem unch_DX (h0 : 0 < c.n) {base : Addr} {m m' : Mem} (h : Unch base [(c.sl DX, 8 * (c.n + 1))] m m') :
    Unch base (slW c [DX, DY]) m m' := by
  refine fun x hx => h x fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  have h1 := hx _ (List.mem_cons_self ..)
  have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have e : c.sl DY = c.sl DX + 8 * c.n := by
    simp (disch := sl_ne) only [sl_eq]; rw [show DY = DX + 1 from rfl, Nat.mul_succ]; omega_using []
  dsimp only at h1 h2 ⊢
  omega_using [h1, h2, e, h0]

/-- The memory `selPt` leaves: all but `o`'s slots. -/
theorem unch_of_three {base : Addr} {m m' : Mem} {a b d l : Nat}
    (h : ∀ x, (ofs base x < a ∨ a + l ≤ ofs base x) → (ofs base x < b ∨ b + l ≤ ofs base x) →
      (ofs base x < d ∨ d + l ≤ ofs base x) → m' x = m x) :
    Unch base [(a, l), (b, l), (d, l)] m m' := fun x hx =>
  h x (hx _ (List.mem_cons_self ..)) (hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))

/-- `R = (x R : y R : R)` if the scalar is `f.1`, else `R` kept
(`Cfg.hfixOne`): only `R`, `T` and `n + 1` words at `DX` written. -/
theorem hfixOne_ok (hc : BaseCfgOk c) {base : Addr} {s : State} (hs : Scr s base size) (f : Nat × Nat × Nat)
    (hf1 : f.1 < 2 ^ (64 * c.n)) :
    WP isa (.block (c.hfixOne f)) s fun s' => KeepRegs [.rax, .r8, .rcx, .rdx] s s' ∧
      Unch base (slW c [DX, DY, TX, TY, TZ, RX, RY, RZ]) s.mem s'.mem ∧
      wordsVal s'.mem base (c.sl RX) c.n = (if wordsVal s.mem base (c.sl K) c.n = f.1 then c.mont f.2.1
        else wordsVal s.mem base (c.sl RX) c.n) ∧
      wordsVal s'.mem base (c.sl RY) c.n = (if wordsVal s.mem base (c.sl K) c.n = f.1 then c.mont f.2.2
        else wordsVal s.mem base (c.sl RY) c.n) ∧
      wordsVal s'.mem base (c.sl RZ) c.n = (if wordsVal s.mem base (c.sl K) c.n = f.1 then c.mont 1
        else wordsVal s.mem base (c.sl RZ) c.n) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hmont : ∀ x, c.mont x < 2 ^ (64 * c.n) := fun x =>
    Nat.lt_trans (mont_lt hc x) hc.p_lt
  obtain hk := wordsVal_lt s.mem base (c.sl K) c.n
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  obtain hDX : c.sl DX + 8 * (c.n + 1) ≤ c.sl DZ := by
    simp (disch := sl_ne) only [sl_eq]; simp only [DX, DZ]; omega_arith
  obtain hDZ := sl_lt c (i := DZ) (j := K) (by decide)
  obtain hKle := sl_le c h7 (i := K) (by decide)
  unfold Cfg.hfixOne
  simp only [List.append_assoc]
  -- `K - k mod 2^(64 n)` into `DX`.
  rw [WP.block_append_iff]
  refine WP.mono (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl DX) (c := 2 ^ (64 * c.n) - f.1) h0
    hKle (by omega_arith) (Or.inr (by omega_arith)) (by omega_arith) (by omega_arith)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain U₁ : Unch base (slW c [DX, DY]) s.mem s₁.mem := unch_DX h0 O₁.unch
  obtain v₁ : wordsVal s₁.mem base (c.sl DX) c.n = 0 ↔ wordsVal s.mem base (c.sl K) c.n = f.1 := by
    rw [wordsVal_low, e₁]
    generalize wordsVal s.mem base (c.sl K) c.n = k at hk ⊢
    constructor
    · intro h
      by_cases hl : f.1 ≤ k
      · rw [show k + (2 ^ (64 * c.n) - f.1) = (k - f.1) + 2 ^ (64 * c.n) by omega_arith,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega_arith)] at h
        omega_arith
      · rw [Nat.mod_eq_of_lt (by omega_arith)] at h; omega_arith
    · intro h; subst h
      rw [show f.1 + (2 ^ (64 * c.n) - f.1) = 2 ^ (64 * c.n) by omega_arith, Nat.mod_self]
  -- The mask.
  rw [WP.block_append_iff]
  refine WP.mono (nzMask_ok hs₁ (n := c.n) (z := c.sl DX) h0 (sl_le c h7 (by decide))) fun s₂ ⟨r₂, k₂⟩ => ?_
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  -- `T = (x R, y R, R)`.
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₂ (n := c.n) (o := c.sl TX) (x := c.mont f.2.1) (sl_le c h7 (by decide))
    (hmont _)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₃ (n := c.n) (o := c.sl TY) (x := c.mont f.2.2) (sl_le c h7 (by decide))
    (hmont _)) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₄ (n := c.n) (o := c.sl TZ) (x := c.mont 1) (sl_le c h7 (by decide))
    (hmont _)) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain hrcx : s₅.gpr .rcx = (if decide (wordsVal s₁.mem base (c.sl DX) c.n ≠ 0) then BitVec.allOnes 64 else 0) := by
    rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), r₂]
  obtain U₅ : Unch base (slW c [TX, TY, TZ]) s₂.mem s₅.mem := by
    refine Unch.cover (O₃.unch.trans (O₄.unch.trans O₅.unch)) fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        Nat.le_refl _, Nat.le_refl _⟩
  -- `R = T` if the scalar is `f.1`.
  refine WP.mono (selPtKeep_ok hs₅ (decide (wordsVal s₁.mem base (c.sl DX) c.n ≠ 0)) hrcx (n := c.n)
    (o := c.pt RX RY RZ) (a := c.pt TX TY TZ) (fun d hd => by
      simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact sl_le c h7 (by decide))
    ⟨sl_apart c (by decide), sl_apart c (by decide), sl_apart c (by decide)⟩ (fun d hd e he => by
      simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false] at hd he
      rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> exact sl_apart c (by decide)))
    fun s' ⟨ex, ey, ez, k', O'⟩ => ?_
  obtain U' : Unch base (slW c [RX, RY, RZ]) s₅.mem s'.mem := unch_of_three O'
  obtain U : Unch base (slW c [DX, DY] ++ (slW c [TX, TY, TZ] ++ slW c [RX, RY, RZ])) s.mem s'.mem :=
    U₁.trans ((k₂.2.1 ▸ U₅ : Unch base _ s₁.mem s₅.mem).trans U')
  -- The slots `selPt` reads.
  obtain sv5 : ∀ i ∈ [RX, RY, RZ], wordsVal s₅.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n := by
    intro i hi
    obtain hi45 : i < 45 ∧ i ∉ [DX, DY, TX, TY, TZ] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    rw [sv_unch (U₁.trans (k₂.2.1 ▸ U₅ : Unch base _ s₁.mem s₅.mem)) h7 hn (i := i) hi45.1
      (apart_slW (l := [DX, DY] ++ [TX, TY, TZ]) hi45.2)]
  obtain ty₅ : wordsVal s₅.mem base (c.sl TY) c.n = c.mont f.2.2 := by
    rw [sv_unch O₅.unch h7 hn (i := TY) (by decide) (apart_slW (l := [TZ]) (by decide))]; exact e₄
  obtain tx₅ : wordsVal s₅.mem base (c.sl TX) c.n = c.mont f.2.1 := by
    rw [sv_unch (O₄.unch.trans O₅.unch) h7 hn (i := TX) (by decide) (apart_slW (l := [TY, TZ]) (by decide))]
    exact e₃
  obtain ⟨sx, sy, sz⟩ : wordsVal s₅.mem base (c.sl RX) c.n = wordsVal s.mem base (c.sl RX) c.n ∧
      wordsVal s₅.mem base (c.sl RY) c.n = wordsVal s.mem base (c.sl RY) c.n ∧
      wordsVal s₅.mem base (c.sl RZ) c.n = wordsVal s.mem base (c.sl RZ) c.n :=
    ⟨sv5 _ (by decide), sv5 _ (by decide), sv5 _ (by decide)⟩
  have fin : ∀ {o t v : Nat}, (wordsVal s'.mem base o c.n =
        if decide (wordsVal s₁.mem base (c.sl DX) c.n ≠ 0) = true then wordsVal s₅.mem base o c.n
        else wordsVal s₅.mem base t c.n) →
      wordsVal s₅.mem base t c.n = v → wordsVal s₅.mem base o c.n = wordsVal s.mem base o c.n →
      wordsVal s'.mem base o c.n = if wordsVal s.mem base (c.sl K) c.n = f.1 then v
        else wordsVal s.mem base o c.n := by
    intro o t v e ht ho
    rw [e]
    by_cases hkf : wordsVal s.mem base (c.sl K) c.n = f.1
    · have hd : ¬ decide (wordsVal s₁.mem base (c.sl DX) c.n ≠ 0) = true := fun h =>
        (of_decide_eq_true h : wordsVal s₁.mem base (c.sl DX) c.n ≠ 0) (v₁.mpr hkf)
      rw [ite_eq_right hd, ite_eq_left hkf, ht]
    · have hd : decide (wordsVal s₁.mem base (c.sl DX) c.n ≠ 0) = true :=
        decide_eq_true fun h => hkf (v₁.mp h)
      rw [ite_eq_left hd, ite_eq_right hkf, ho]
  exact ⟨(k₁.mono (by decide)).trans ((Keeps.regs k₂ |>.mono (by decide)).trans ((k₃.mono (by decide)).trans
    ((k₄.mono (by decide)).trans ((k₅.mono (by decide)).trans (k'.mono (by decide)))))), U,
    fin ex tx₅ sx, fin ey ty₅ sy, fin ez e₅ sz⟩

/-- The results the comb cannot give (`h.fix`, each `(k, x, y)` with
`[k]G = (x, y)`): for the scalar `k` in `K`, `R` represents `[k]G` if it did
before where `Q`, or `k` is one of the list's. -/
theorem hfixes_ok (hc : BaseCfgOk c) (hC : Law c.C) {base : Addr} {k : Nat} {Q : Prop} :
    ∀ (l : List (Nat × Nat × Nat)),
      (∀ f ∈ l, f.1 < c.C.n ∧ f.2.1 < c.C.p ∧ f.2.2 < c.C.p ∧ mul f.1 (G c.C) = ptN c.C f.2) →
      ∀ {s : State}, Scr s base size → wordsVal s.mem base (c.sl K) c.n = k →
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s.mem base x c.n < c.C.p) →
      (k < c.C.n → Q → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
        (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) →
      WP isa (.block (l.flatMap c.hfixOne)) s fun s' => KeepRegs [.rax, .r8, .rcx, .rdx] s s' ∧
        Unch base (slW c [DX, DY, TX, TY, TZ, RX, RY, RZ]) s.mem s'.mem ∧
        (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
        (k < c.C.n → (Q ∨ ∃ f ∈ l, f.1 = k) → Rep c.C (tmv c.C c.n base s' (c.sl RX))
          (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C)))
  | [], _, s, _, _, hlt, hR => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, hlt, fun hk hq =>
      hR hk (hq.resolve_right fun ⟨_, hf, _⟩ => absurd hf List.not_mem_nil)⟩
  | f :: l, hl, s, hs, hk, hlt, hR => by
    have h7 := hc.n10
    have hn := hs.nowrap
    obtain ⟨hf1, hfx, hfy, hfG⟩ := hl f (List.mem_cons_self ..)
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (hfixOne_ok hc hs f (Nat.lt_trans hf1 hc.n_lt)) fun s₁ ⟨k₁, U₁, ex, ey, ez⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    obtain hk₁ : wordsVal s₁.mem base (c.sl K) c.n = k := by
      rw [sv_unch U₁ h7 hn (i := K) (by decide) (apart_slW (by decide))]; exact hk
    rw [hk] at ex ey ez
    obtain hlt₁ : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s₁.mem base x c.n < c.C.p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex]; split
        · exact mont_lt hc _
        · exact hlt _ (List.mem_cons_self ..)
      · rw [ey]; split
        · exact mont_lt hc _
        · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rw [ez]; split
        · exact mont_lt hc _
        · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    obtain hR₁ : k < c.C.n → (Q ∨ f.1 = k) → Rep c.C (tmv c.C c.n base s₁ (c.sl RX))
        (tmv c.C c.n base s₁ (c.sl RY)) (tmv c.C c.n base s₁ (c.sl RZ)) (mul k (G c.C)) := by
      intro hkn hq
      by_cases hkf : k = f.1
      · simp only [tmv]
        rw [ex, ey, ez, ite_eq_left hkf, ite_eq_left hkf, ite_eq_left hkf, toM_cmont hc, toM_cmont hc,
          toM_cmont hc, hkf, hfG]
        exact rep_affine' hC _ _
      · simp only [tmv]
        rw [ex, ey, ez, ite_eq_right hkf, ite_eq_right hkf, ite_eq_right hkf]
        exact hR hkn (hq.resolve_right fun e => hkf e.symm)
    refine WP.mono (hfixes_ok hc hC l (fun f hf => hl f (List.mem_cons_of_mem _ hf)) hs₁ hk₁ hlt₁ hR₁)
      fun s' ⟨k', U', L', R'⟩ => ⟨(k₁.trans k'), ?_, L', fun hkn hq => R' hkn ?_⟩
    · exact Unch.cover (U₁.trans U') fun w hw =>
        ⟨w, (List.mem_append.mp hw).elim id id, Nat.le_refl _, Nat.le_refl _⟩
    · rcases hq with hq | ⟨f', hf', e⟩
      · exact .inl (.inl hq)
      · rcases List.mem_cons.mp hf' with rfl | hf'
        · exact .inl (.inr e)
        · exact .inr ⟨f', hf', e⟩

/-- `vg_<curve>_mul_base`'s body by the signed comb of `h` (`Cfg.mulBaseH`):
`R = [k]G` for the scalar `k < n` in `K`, having written only `R`, the
comb's slots, `EM` and the table of bits. -/
theorem mulBaseHJ_ok (hc : BaseCfgOk c) (hC : Law c.C) {h : HCombData} {P : Point c.C} (hf : HCombJFacts c h P)
    {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p) (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0)
    (hTM : TblMem s (s.syms h.d.tsym) (c.combWords h.d))
    (hout : ∀ i < (c.combWords h.d).length, ∀ b < 8,
      size ≤ ofs base (s.syms h.d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (c.mulBaseH h).inline s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base (slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] ++
        [(bitsAt c.n 0, 64 * c.n + 8)]) s.mem s'.mem ∧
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
  show WP isa (.seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl DX) (c.hcombC0 h.d h.s)))
    (.seq (bits (c.sl DX) (bitsAt c.n 0) (8 * c.n)) (.seq (.block (setConst c.n (c.sl EM) (c.mont (if h.dblA then c.C.a else c.C.b))))
    (.seq ((c.combCfgHJ h).combHJ h.s).inline (.block (h.fix.flatMap c.hfixOne)))))) s _
  -- `k + c₀` into `DX`.
  refine WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl DX)
    (c := c.hcombC0 h.d h.s) h0 hKle (by omega_arith) (Or.inr (by omega_arith)) (by omega_arith)
    (by rw [hk0]; omega_arith)) fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hk0] at e₁
  -- Its low words' bits.
  refine WP.seq (WP.mono_syms (bits_ok hs₁ (n := c.n) (src := c.sl DX) (dst := bitsAt c.n 0) h0 (by omega_arith)
    (sl_le c h7 (by decide)) hbl (Or.inl (sl_below_bits c (i := DX) (by decide) 0 0 (.inl (by decide)))))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [wordsVal_low, e₁] at b₂
  -- `b R mod p` (`a R mod p` for `h.dblA`) in `EM`.
  refine WP.seq (WP.mono_syms (setConst_ok hs₂ (n := c.n) (o := c.sl EM) (x := c.mont (if h.dblA then c.C.a else c.C.b))
    (sl_le c h7 (by decide)) (Nat.lt_trans (mont_lt hc _) hc.p_lt)) fun s₃ ⟨e₃, k₃, O₃⟩ sy₃ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain U₃ : Unch base ((slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)]) ++ slW c [EM]) s.mem s₃.mem :=
    ((unch_DX h0 O₁.unch).trans O₂.unch).trans O₃.unch
  obtain ap₃ : ∀ {i}, i < 45 → i ∉ [DX, DY, EM, TMP] →
      ∀ w ∈ (slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)]) ++ slW c [EM],
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro i hi hl
    refine apart_append (apart_append (apart_slW fun h' => hl ?_) fun w hw => ?_) (apart_slW fun h' => hl ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega_using [h']
    · rw [List.mem_singleton.mp hw]
      exact Or.inl (sl_below_bits c hi 0 0 (.inl fun e => hl (by rw [e]; decide)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega_using [h']
  obtain hmp₃ : wordsVal s₃.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch U₃ h7 hn (i := MP) (by decide) (ap₃ (by decide) (by decide))).trans hmp
  obtain hz₃ : wordsVal s₃.mem base (c.sl ZERO) c.n = 0 :=
    (sv_unch U₃ h7 hn (i := ZERO) (by decide) (ap₃ (by decide) (by decide))).trans hz
  obtain hk₃ : wordsVal s₃.mem base (c.sl K) c.n = k :=
    (sv_unch U₃ h7 hn (i := K) (by decide) (ap₃ (by decide) (by decide))).trans hk0
  obtain hTM₃ : TblMem s₃ (s.syms h.d.tsym) (c.combWords h.d) :=
    hTM.of_unch (by rw [k₃.rd, k₃.wr, k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₃ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> exact sl_le c h7 (by decide)
        · rw [List.mem_singleton.mp hw]; exact hbl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        rw [List.mem_singleton.mp hi]; exact sl_le c h7 (by decide)) hout
  -- The comb, from the bits of `B = (k + c₀) mod 2^N`.
  obtain hF : TCombFixedZ (c.combCfgHJ h) c.C base size s₃ ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s)
      (s.syms h.d.tsym) (tcombWords (c.combCfgHJ h).M.n (2 ^ (64 * (c.combCfgHJ h).M.n)) c.C.p h.d.tbl) := by
    refine ⟨fun x hx => ?_, hz₃, fun t ht => ?_,
      by rw [sy₃, sy₂, sy₁]; rfl, hTM₃, hout⟩
    · simp only [combRo, TCombCfg.toComb, Cfg.combCfgHJ, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt e₃ (mont_lt hc _)
      · exact lt_of_eq_of_lt e₃ (mont_lt hc _)
      · exact lt_of_eq_of_lt hz₃ (by omega_arith)
    · change t < c.hcombN h.d h.s at ht
      change s₃.mem (off base (bitsAt c.n 0 + t)) = _
      have ht' : t < 64 * c.n := Nat.lt_of_lt_of_le ht hN
      rw [O₃.unch.byte (fun w hw => by
        rw [List.mem_singleton.mp hw]
        have := sl_below_bits c (i := EM) (by decide) 0 0 (.inl (by decide)); dsimp only; omega_arith)
        (by omega_arith), b₂ t ht', Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true ht',
        decide_eq_true ht]
  obtain hnc := hf.nc
  obtain hw := hf.w
  obtain eN : c.hcombNc h.d h.s * h.d.w * h.s = c.hcombN h.d h.s := mul3 _ _ _
  obtain hsafe : HSafe c.C ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) h.d.w h.s (c.hcombNc h.d h.s)
      (k < c.C.n ∧ ∀ f ∈ h.fix, f.1 ≠ k) := fun ⟨hk', hfx⟩ => hf.hsafe k hk' hfx
  obtain hDb : HDblOk (c.combCfgHJ h) c.C base s₃ := ⟨hf.am3, fun e => by
    show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem _ (c.sl EM) c.n) = _
    have e' : h.dblA = true := e
    simp only [e₃, e', ↓reduceIte]; exact toM_cmont hc _⟩
  refine WP.seq (WP.mono_syms (combHJ_ok (tcombLayHJ hc hf) hC (zDvd_of_hVals hC hf.ord (hValsHJ hc hf)) (hValsHJ hc hf) hc.p_lt hDb hs₃
    (modP_of hc hmp₃) hF rfl (hcombN_eqHJ h) (by show h.d.w * h.s < 2 ^ 31; rw [hf.s2]; omega_arith) (by show c.n ≤ 10; omega_arith)
    (by rw [hf.s2]; decide) hnc.1 hnc.2
    hsafe)
    fun s₄ ⟨K₄, U₄, M₄, L₄, R₄⟩ sy₄ => ?_)
  obtain hs₄ := hs₃.of_keepRegs K₄ (rdi_not_powClob _)
  rw [tcombWHJ_eq, hzw_eqHJ] at U₄
  obtain ap₄ : ∀ {i}, i < 45 → i ∉ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] →
      ∀ w ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
        [(bitsAt c.n 0 + c.hcombN h.d h.s, 8 * 0)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro i hi hl
    refine apart_append (apart_slW hl) fun w hw => ?_
    rw [List.mem_singleton.mp hw]
    exact Or.inl (sl_below_bits c hi 0 _ (.inl fun e => hl (by rw [e]; decide)))
  obtain hk₄ : wordsVal s₄.mem base (c.sl K) c.n = k :=
    (sv_unch U₄ h7 hn (i := K) (by decide) (ap₄ (by decide) (by decide))).trans hk₃
  obtain hmp₄ : wordsVal s₄.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch U₄ h7 hn (i := MP) (by decide) (ap₄ (by decide) (by decide))).trans hmp₃
  -- `R = [k]G` where the comb's last addition is safe.
  obtain hR₄ : k < c.C.n → (k < c.C.n ∧ ∀ f ∈ h.fix, f.1 ≠ k) →
      Rep c.C (tmv c.C c.n base s₄ (c.sl RX)) (tmv c.C c.n base s₄ (c.sl RY)) (tmv c.C c.n base s₄ (c.sl RZ))
        (mul k (G c.C)) := fun hlt hg => by
    have R' := R₄ hg
    obtain hN1 : 1 ≤ c.hcombN h.d h.s :=
      Nat.mul_pos (Nat.mul_pos (by omega_arith) (by rw [hf.s2]; decide)) (by omega_arith)
    obtain hnle : c.C.n ≤ 2 ^ c.hcombN h.d h.s := Nat.le_of_lt hf.nlt
    rw [hHi_zero, show c.hcombNc h.d h.s * (c.combCfgHJ h).w * h.s = c.hcombN h.d h.s from eN, Nat.mod_mod, hc0d,
      hamb_final hC hf.hamb.onP hf.hamb.dbl hf.hamb.ord hlt hnle hN1 hc.n_odd] at R'
    exact R'
  refine WP.mono (hfixes_ok hc hC h.fix hf.fix hs₄ hk₄ L₄ hR₄) fun s' ⟨k', U', L', R'⟩ => ⟨?_, ?_, ?_, L', ?_⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    obtain c₅ : ∀ r ∈ [Reg.rax, .r8, .rcx, .rdx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
      · simp [powClob, clob]
      · simp [powClob, clob]
    exact ((((k₁.mono c₁).trans (k₂.mono c₂)).trans
      (k₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [powClob, clob])).trans K₄).trans (k'.mono c₅)
  · refine Unch.cover (U₃.trans (U₄.trans U')) fun w hw' => ?_
    obtain sub : ∀ l : List Nat, (∀ i ∈ l, i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
        TMP, EM]) → ∀ w ∈ slW c l, ∃ w' ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
          TMP, EM] ++ [(bitsAt c.n 0, 64 * c.n + 8)], w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 :=
      fun l hl w hw => ⟨w, List.mem_append_left _ (List.map_subset _ hl hw), Nat.le_refl _, Nat.le_refl _⟩
    rcases List.mem_append.mp hw' with h3 | h4
    · rcases List.mem_append.mp h3 with h3 | h3
      · rcases List.mem_append.mp h3 with h3 | h3
        · exact sub _ (by decide) w h3
        · rw [List.mem_singleton.mp h3]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact sub _ (by decide) w h3
    · rcases List.mem_append.mp h4 with h4 | h4
      · rcases List.mem_append.mp h4 with h4 | h4
        · exact sub _ (by decide) w h4
        · rw [List.mem_singleton.mp h4]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by dsimp only; omega_arith,
            by dsimp only; omega_arith⟩
      · exact sub _ (by decide) w h4
  · exact modP_of hc ((sv_unch U' h7 hn (i := MP) (by decide) (apart_slW (by decide))).trans hmp₄)
  · intro hlt
    refine R' hlt ?_
    by_cases hx : ∃ f ∈ h.fix, f.1 = k
    · exact .inr hx
    · exact .inl ⟨hlt, fun f hf' e => hx ⟨f, hf', e⟩⟩

/-- `HCombJFacts.hsafe` where `2^N < 2 n`, so that every addition but the last
is safe (`hsafe2`), from the last addition's: for every `k < n` not in
`h.fix`, `n ∤ k - d` for its first digit `d`. -/
theorem hsafe_of_bound (hodd : c.C.n % 2 = 1) {h : HCombData} (s2 : h.s = 2) (hw : 1 ≤ h.d.w)
    (hnc : 1 ≤ c.hcombNc h.d h.s) (n2 : 2 ^ c.hcombN h.d h.s < 2 * c.C.n) (nlt : c.C.n < 2 ^ c.hcombN h.d h.s)
    (safe : ∀ k < c.C.n, (∀ f ∈ h.fix, f.1 ≠ k) →
      ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + c.hcombC0 h.d h.s) h.d.w h.s 0 0)) :
    ∀ k < c.C.n, (∀ f ∈ h.fix, f.1 ≠ k) →
    ∀ i < h.s, ∀ j, 1 ≤ j → j ≤ c.hcombNc h.d h.s → (j < c.hcombNc h.d h.s ∨ i + 1 < h.s) →
      ¬ (c.C.n : Int) ∣ (2 * hHi ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) h.d.w h.s (c.hcombNc h.d h.s) (i + 1) +
        hPartT ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) h.d.w h.s (c.hcombNc h.d h.s) i j) ∧
      ¬ (c.C.n : Int) ∣ (2 * hHi ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) h.d.w h.s (c.hcombNc h.d h.s) (i + 1) +
        hPartT ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) h.d.w h.s (c.hcombNc h.d h.s) i j -
        hDig ((k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) h.d.w h.s (j - 1) i) := by
  intro k hlt hfx
  obtain eN : c.hcombNc h.d h.s * h.d.w * h.s = c.hcombN h.d h.s := mul3 _ _ _
  have hc0d : c.hcombC0 h.d h.s = (2 ^ c.hcombN h.d h.s - 1 - c.C.n) / 2 := rfl
  obtain hN1 : 1 ≤ c.hcombN h.d h.s := Nat.mul_pos (Nat.mul_pos (by omega_arith) (by rw [s2]; decide)) (by omega_arith)
  refine hsafe2 (C := c.C) (B := (k + c.hcombC0 h.d h.s) % 2 ^ c.hcombN h.d h.s) (t := h.d.w)
    (nc := c.hcombNc h.d h.s) s2 hw hnc (by rw [eN]; exact n2) hodd fun hd => safe k hlt hfx ?_
  obtain hlt2 : k + c.hcombC0 h.d h.s < 2 ^ c.hcombN h.d h.s := by rw [hc0d]; omega_arith
  rw [Nat.mod_eq_of_lt hlt2] at hd
  rw [hHi_zero_eq (k := k) (n := c.C.n) hlt (by rw [eN]; exact Nat.le_of_lt nlt) hodd (by rw [eN]; exact hN1)
    (by rw [eN]; rfl)] at hd
  refine dvd_of_dvd_two hodd ?_
  have : 2 * ((k : Int) - hDig (k + c.hcombC0 h.d h.s) h.d.w h.s 0 0) =
      (2 * (k : Int) - c.C.n - 2 * hDig (k + c.hcombC0 h.d h.s) h.d.w h.s 0 0) + c.C.n := by omega_using []
  rw [this]
  exact Int.dvd_add hd (Int.dvd_refl _)

end VG.Proof.Ecdsa.X86_64
