module

public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Avx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HComb4Avx2
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.P384.HCombK1
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-384 on x86-64 with AVX2: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the signed comb in AVX2 vectors and the results for the
scalars its last addition fails for, between saving and restoring the
callee-saved registers, which it keeps past `1 / R`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P384 (Cv)
open VG.Proof.Weierstrass.OddComb (Hyp)
open VG.Proof.Fe48.X86_64.P384.Comb (MP tm Tab)
open VG.Proof.Fe48.X86_64.P384.Avx2.HComb4 (fW4 comb4_ok HTab4)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-- What `vg_p384_mul_base_avx2_noadx` writes: the comb's, the slots of the
results it sets after it, and where it keeps the callee-saved registers. -/
abbrev mbWA : List (Nat × Nat) := (6080, 48) :: fW4 ++ slW p384sv [DX, DY, TX, TY, TZ, RX, RY, RZ]

theorem saved_atA : ∀ q ∈ mulBaseSavedP384Avx2, 6080 ≤ q.2 ∧ q.2 + 8 ≤ 6128 := by decide

theorem slotsA : Spill.Slots mulBaseSavedP384Avx2 := by decide

namespace NoAdx

/-! ## Without ADX: the signed comb in vectors with the baseline's products (`p384sv`) -/

/-- `p384sv` (`p384s` inverting with `vg_inv6_avx2`) is a valid configuration. -/
theorem p384sv_ok (hI : InvSounds) (hIA : InvSoundsA) : CfgOk p384sv where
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
  sh := by rw [show p384sv.sh = p384.sh from rfl, p384_sh]; decide
  comb _ h := by cases h
  inv _ := ⟨by decide, @hI _ _ Proof.P384.p_prime,
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384sv.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  invA _ := ⟨rfl, by decide +kernel, by decide +kernel, @hIA _ _ Proof.P384.p_prime,
    @hIA _ p384sv.C.n_ne_zero Proof.P384.n_prime⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ := by decide


theorem n6 : p384sv.n = 6 := rfl

theorem fixed_mbWA : FixedOk p384sv mbWA := by unfold FixedOk; decide

private theorem tbl_at {m : Mem} {T : Addr} (a b : Nat) : wordsVal m (T + BitVec.ofNat 64 a) b 6 = wordsVal m T (a + b) 6 :=
  VG.Proof.Fe48.X86_64.Comb.words_eq 6 b (a + b) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

private theorem p_lt6 {n m : Nat} (hn : n = 6) (hm : m = p) (h : m < 2 ^ (64 * n)) : p < 2 ^ (64 * 6) := by
  subst hn hm; exact h

private theorem tm6 {n : Nat} (hn : n = 6) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

/-- The signed comb's entries. -/
def xyS4 (c e : Nat) : Fin p × Fin p := (Fin.ofNat p (combAt Impl.P384.hcomb64 c e).1, Fin.ofNat p (combAt Impl.P384.hcomb64 c e).2)

theorem hcomb64_shape : Impl.P384.hcomb64.length = 16 ∧ ∀ c < 16, (Impl.P384.hcomb64.getD c []).length = 32 :=
  Proof.Weierstrass.hamb_shape_of_check Proof.P384.hcomb64Checks

theorem colsVal_of_shifts (m : Mem) (T : Addr) : ∀ (d n x : Nat), x < 2 ^ (64 * n) →
    (∀ j < n, m.readW (T + BitVec.ofNat 64 (d + 256 * j)) 64 = BitVec.ofNat 64 (x >>> (64 * j))) →
    VG.Proof.Fe48.X86_64.P384.Avx2.HComb4.colsVal m T d n = x
  | _, 0, x, hx, _ => by simp only [Nat.mul_zero, Nat.pow_zero] at hx; simp only [VG.Proof.Fe48.X86_64.P384.Avx2.HComb4.colsVal]; omega
  | d, n + 1, x, hx, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero] at h0
    have hr := colsVal_of_shifts m T (d + 256) n (x >>> 64) (by
        rw [Nat.shiftRight_eq_div_pow]
        rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add] at hx
        exact Nat.div_lt_of_lt_mul hx) fun j hj => by
      rw [show d + 256 + 256 * j = d + 256 * (j + 1) by omega, h (j + 1) (by omega), ← Nat.shiftRight_add,
        show 64 + 64 * j = 64 * (j + 1) by omega]
    rw [VG.Proof.Fe48.X86_64.P384.Avx2.HComb4.colsVal, hr, h0, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := Nat.mod_add_div x (2 ^ 64)
    omega

/-- Word `j` of column `c` of table `t`: word `c mod n` of the entry's `x` (`c < n`) or `y`. -/
theorem tcombWordsCols_getD {n H J : Nat} {tbl : List (List (Nat × Nat))} (hJ : tbl.length = J)
    (hH : ∀ j < J, (tbl.getD j []).length = H) {j c m : Nat} (hj : j < J) (hc : c < 2 * n) (hm : m < H) :
    (tcombWordsCols n tbl).getD (j * (2 * n * H) + (c * H + m)) 0 =
      wordOf (if c < n then (combAt tbl j m).1 else (combAt tbl j m).2) (c % n) := by
  unfold tcombWordsCols
  have hl : ∀ t ∈ tbl, ((List.range (2 * n)).flatMap fun c => t.map fun e => wordOf (if c < n then e.1 else e.2) (c % n)).length =
      2 * n * H := fun t ht => by
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
    have := hH j' (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at this
    simp only [Option.getD_some] at this
    rw [length_flatMap_uniform _ H _ fun c _ => by rw [List.length_map, this]]
    simp
  rw [getD_flatMap_uniform _ (2 * n * H) 0 tbl [] hl j (by omega) _ (by
      have := Nat.mul_le_mul_right H (show c + 1 ≤ 2 * n from hc); rw [Nat.succ_mul] at this; omega)]
  have hr : (List.range (2 * n)).getD c 0 = c := by rw [List.getD_eq_getElem?_getD, List.getElem?_range hc]; rfl
  have hm' : m < (tbl.getD j []).length := by rw [hH j hj]; exact hm
  rw [getD_flatMap_uniform _ H 0 _ 0 (fun c _ => by rw [List.length_map, hH j hj]) c (by simp; exact hc) m hm,
    List.getD_eq_getElem?_getD, List.getElem?_map, hr, List.getElem?_eq_getElem hm']
  simp only [Option.map_some, Option.getD_some, combAt]
  rw [show (tbl.getD j []).getD m (0, 0) = (tbl.getD j [])[m] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']; rfl]

/-- The tables stored by columns, plain. -/
theorem htab4_of {base T : Addr} {s : State} (hs : s.syms "VG_P384_HCOMB64" = T) (hok : HambOk Cv (ptN Cv Proof.P384.hcomb64P) 16 6 4 Impl.P384.hcomb64)
    (hT : TblMem s T (tcombWordsCols 6 Impl.P384.hcomb64))
    (hlen : (tcombWordsCols 6 Impl.P384.hcomb64).length = 6144)
    (hout : ∀ i < (tcombWordsCols 6 Impl.P384.hcomb64).length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    HTab4 base T xyS4 s := by
  rw [hlen] at hout
  refine ⟨hs, by have := hT.rd; rw [hlen] at this; exact this, fun i hi => ?_, fun j hj e he => ?_⟩
  · have := hout (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    exact this
  · have hp : p < 2 ^ (64 * 6) := by decide +kernel
    have hlt := hok.lt j hj e (by decide +revert)
    have wd : ∀ k < 12, s.mem.readW (T + BitVec.ofNat 64 (3072 * j + 8 * e + 256 * k)) 64 =
        wordOf (if k < 6 then (combAt Impl.P384.hcomb64 j e).1 else (combAt Impl.P384.hcomb64 j e).2) (k % 6) := fun k hk => by
      have := hT.val (j * (2 * 6 * 32) + (k * 32 + e)) (by rw [hlen]; omega)
      rw [tcombWordsCols_getD hok.len (fun c hc => hok.lenH c hc) hj (by omega) he] at this
      rw [← this]
      exact congrArg (fun x => s.mem.readW (T + BitVec.ofNat 64 x) 64) (by omega)
    have cx := colsVal_of_shifts s.mem T (3072 * j + 8 * e) 6 _ (Nat.lt_trans hlt.1 hp) fun k hk => by
      rw [wd k (by omega), ifT hk, Nat.mod_eq_of_lt hk]; rfl
    have cy := colsVal_of_shifts s.mem T (3072 * j + 8 * e + 1536) 6 _ (Nat.lt_trans hlt.2 hp) fun k hk => by
      rw [show 3072 * j + 8 * e + 1536 + 256 * k = 3072 * j + 8 * e + 256 * (6 + k) by omega, wd (6 + k) (by omega),
        ifF (by omega), show (6 + k) % 6 = k by omega]; rfl
    rw [cx, cy, VG.Proof.Fe48.X86_64.P384.Avx2.HComb4.tenc, Fin.mul_one, Fin.mul_one]
    rfl

theorem hent4_of (hL : Law Spec.P384.curve) : ∀ c < 16, ∀ e < 32,
    Rep Cv (xyS4 c e).1 (xyS4 c e).2 1 (zmul (hVal 6 4 c e) (ptN Cv Proof.P384.hcomb64P)) := fun c hc e he => by
  rw [(Proof.P384.hcomb64Ok hL).entry c hc e (by decide +revert)]
  exact rep_affine' hL _ _

theorem fix_okA (hL : Law Spec.P384.curve) : ∀ f ∈ Impl.Fe48.X86_64.P384.HComb.fix,
    f.1 < p384sv.C.n ∧ f.2.1 < p384sv.C.p ∧ f.2.2 < p384sv.C.p ∧ mul f.1 (G p384sv.C) = ptN p384sv.C f.2 := fun f hf => by
  simp only [Impl.Fe48.X86_64.P384.HComb.fix, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P384.mulK1 hL⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P384.mulNK1 hL⟩

/-- The comb's tables at `VG_P384_HCOMB64`, plain. -/
theorem wordsP : p384sv.combWords p384h4.d = tcombWordsCols 6 Impl.P384.hcomb64 := by
  exact VG.Proof.Ecdsa.X86_64.combWords_cols (c := p384sv) rfl p384h4.d

theorem fprog_inlineOk : (fprogB p384sv.MP' [.mul 832 832 880]).InlineOk = true := by decide +kernel

theorem mulBaseAvx2_gMul (hI : InvSounds) (hIA : InvSoundsA) (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) :
    GMul p384sv true mulBaseP384Avx2NoAdx.inlineAll mbWA := by
  have hc := (p384sv_ok hI hIA).toBaseCfgOk
  refine ⟨fixed_mbWA, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of_gtab (d := p384h4.d) rfl hp hS.rd hS.unch
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hS.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi mulBaseSavedP384Avx2 ++ [.movqR .rsi .xmm10])) (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb4.comb p384sv.MP').inlineAll
    (.block (Impl.Fe48.X86_64.P384.HComb.fix.flatMap p384sv.hfixOne ++ Spill.restoreCode .rdi mulBaseSavedP384Avx2)))) s _
  refine WP.seq (WP.mono_syms (Spill.save_park_ok .rdi mulBaseSavedP384Avx2 .rsi .xmm10 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atA q hq
    exact ⟨_, hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(6080, 48)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atA q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr mulBaseSavedP384Avx2 := m₁ ▸ Spill.saveMem_saved _ _ _ _ slotsA
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁ _ (by decide)]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (tcombWordsCols 6 Impl.P384.hcomb64).length = 6144 := by decide +kernel
  rw [wordsP] at hTM₁ hout
  have hk : wordsVal s₁.mem base 1552 6 = kv p384sv s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  have hT6 := Proof.P384.hcomb64Ok hL
  refine WP.seq (WP.mono_syms (comb4_ok ⟨rfl, rfl, rfl⟩ fprog_inlineOk hs₁ (modP_of hc F₁.mp)
    (htab4_of (by rw [sy₁]; rfl) hT6 hTM₁ hlen hout)
    hL (p384sv_ok hI hIA).am3 hO hT6.onP (fun h => by unfold ptN at h; cases h) hT6.dbl hT6.ord (hent4_of hL) hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have hs₂ : Scr s₂ base size := hs₁.of_keepRegs K₂ (by decide)
  have hk₂ : wordsVal s₂.mem base (p384sv.sl K) p384sv.n = kv p384sv s₀ := (U₂.wordsVal (by decide) (by decide)).trans hk
  rw [WP.block_append_iff]
  refine WP.mono (hfixes_ok hc hL (Q := 0 < kv p384sv s₀ ∧ kv p384sv s₀ ≠ Impl.Fe48.X86_64.P384.HComb.k1 ∧
      kv p384sv s₀ ≠ Spec.P384.curve.n - Impl.Fe48.X86_64.P384.HComb.k1) _ (fix_okA hL) hs₂ hk₂ L₂ fun hkn ⟨q0, q1, q2⟩ => by
    have := R₂ q0 hkn q1 q2
    rw [← tm6 (s := s₂) n6, ← tm6 (s := s₂) n6, ← tm6 (s := s₂) n6] at this
    exact this) fun s₃ ⟨K₃, U₃, L₃, R₃⟩ => ?_
  have U₂₃ : Unch base mbWA s.mem s₃.mem := ((U₁.trans U₂).trans U₃).cover (by decide)
  have sv₃ : Spill.Saved s₃.mem base s.gpr mulBaseSavedP384Avx2 := fun q hq => by
    have := saved_atA q hq
    refine (U₃.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans
      ((U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq))
    · have ap : 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080 := (by decide : ∀ w ∈ slW p384sv [DX, DY, TX, TY, TZ, RX, RY, RZ], 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080) w hw
      omega_using [ap, this]
    · have ap : 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080 := (by decide : ∀ w ∈ fW4, 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080) w hw
      omega_using [ap, this]
  have K₂₃ : KeepRegs (powClob 6) s₁ s₃ := K₂.trans (K₃.mono (by decide))
  have rdi₃ : s₃.gpr .rdi = base := by rw [K₂₃.gpr _ (by decide), g₁ _ (by decide), hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi mulBaseSavedP384Avx2 s.gpr s₃ (by decide) (fun q hq => ?_) (by rw [rdi₃]; exact sv₃))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₃, K₂₃.wr, wr₁]
    have := saved_atA q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂₃.rd, rd₁], by rw [wrs, K₂₃.wr, wr₁]⟩, by rw [ms]; exact U₂₃,
    by rw [ms]; exact M₂.unch U₃ (by decide) hn, by rw [ms]; exact L₃, fun h h' => ?_⟩
  · by_cases h : r ∈ mulBaseSavedP384Avx2.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂₃.gpr r hr, g₁ r (by rintro rfl; exact hr (by decide))]
  · have := R₃ h' (by
      by_cases e1 : kv p384sv s₀ = Impl.Fe48.X86_64.P384.HComb.k1
      · exact .inr ⟨_, List.mem_cons_self .., e1.symm⟩
      · by_cases e2 : kv p384sv s₀ = Spec.P384.curve.n - Impl.Fe48.X86_64.P384.HComb.k1
        · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), e2.symm⟩
        · exact .inl ⟨h, e1, e2⟩)
    have e (x : Nat) : tmv p384sv.C p384sv.n base s' x = tmv p384sv.C p384sv.n base s₃ x := by unfold tmv; rw [ms]
    rw [e, e, e]
    exact this

/-- `preS_of` for `p384sv`. -/
theorem preSV_of {s : State} (h : signX86_64S.pre s) : Pre p384sv s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  have hcc : p384sv.combConsts = [("VG_P384_HCOMB64", p384sW)] := by
    show [("VG_P384_HCOMB64", p384sv.combWords p384h4.d)] = [("VG_P384_HCOMB64", p384s.combWords p384h4.d)]
    rw [wordsP, p384s_combWords]
  refine ⟨by rw [h1, hcc, show p384sv.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, hcc, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_avx2 : signP384Avx2NoAdx.InlineOkN 4 = true := by lit_decide

theorem sign_inlineAll_avx2 : (signP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = signP p384sv mulBaseP384Avx2NoAdx.inlineAll := by kernel_rfl

private theorem sign_parkP_avx2 : parkP (signP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

private theorem sign_tailXP_avx2 : tailXP (signP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem sign_x86_avx2 (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hIA : InvSoundsA) (s : State)
    (hs : signX86_64S.pre s) :
    ∃ t s', Exec isa signP384Avx2NoAdx.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okV (p384sv_ok hI hIA).toBaseCfgOk hL (mulBaseAvx2_gMul hI hIA hL hO)
    (by have h := sign_parkP_avx2; rw [sign_inlineAll_avx2] at h; exact h)
    (by have h := sign_tailXP_avx2; rw [sign_inlineAll_avx2] at h; exact h) (preSV_of hs)
  replace he := SameRuns.of_joinCallsTo sign_inlineAll_avx2 _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_avx2
  have hmx : signP384Avx2NoAdx.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_avx2)).2.2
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

/-- Constant time, with the writable regions in the taint: the inversion keeps its pass count in a
scratch slot. -/
theorem sign_ct_avx2 : ConstantTime isa signX86_64S.pre signX86_64S.pub signP384Avx2NoAdx :=
  VG.Taint.constantTime (A := taintSym ["VG_P384_HCOMB64"]) signTB
    (fun _ _ h₁ h₂ hp => ⟨signTB_agree h₁ h₂ hp, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hp.2.2.2.2.2.2⟩) (by taint_decide)

theorem post_patchS4 (s b : State) (hv : Mem) (u : Nat → BitVec 64) (hs : signX86_64S.pre s)
    (hc : Clear (holeN (s.gpr .rsp) 4) s) (hp : signX86_64S.post s b) :
    signX86_64S.post s (b.patch (holeN (s.gpr .rsp) 4) hv u) := by
  have hb := Clear.wr_bytes hc (p := s.gpr .rdi) (n := 96) (by rw [hs.2.1]; simp) (by decide)
  simpa only [signX86_64S, signX86_64, State.patch_gpr, bytesAt_patch hb] using hp

/-- `sign_call_x86` with AVX2: its calls nest four deep (the comb's steps call the selection and the products, which
call their tiles), so it needs the 32 bytes below `rsp`. -/
theorem sign_call_x86_avx2 (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (hIA : InvSoundsA) (s : State) (hs : signX86_64S.pre s) (hc : Clear (holeN (s.gpr .rsp) 4) s) :
    ∃ t s', Exec isa signP384Avx2NoAdx s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' :=
  ok_of_inlineAll (k := signX86_64S) sign_inlineOk_avx2 (by decide) (sign_x86_avx2 hL hO hI hIA)
    (fun s b hv u hs hc hp => post_patchS4 s b hv u hs hc hp) s ⟨hs, hc⟩

/-! ## Stack for calls nested deep -/

theorem abi_wf0_n {n : Nat} (ws : List Nat) (s : State) (h : abi.wf ws n s) : abi.wf ws 0 s := by
  simp only [abi] at h ⊢
  split at h
  · rename_i hl; simp only [hl, ite_true]
  · rename_i hl; simp only [hl, ite_false]; exact ⟨trivial, h.2⟩

/-- A contract with `n` bytes of stack asks more than the same with none. -/
theorem pre_stack0_n {n : Nat} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withConsts (c :: cs)).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pre s) :
    (sig.contract (abi.withConsts (c :: cs)) pre post wa 0 leak).pre s := by
  simp only [Sig.contract] at h ⊢
  split at h
  · exact h.elim
  · obtain ⟨⟨hw, hdrop, hheld, hct, hal⟩, hrd, hwr, hpw, hres, hb, hp⟩ := h
    have hsub : ∀ r ∈ (abi.withConsts (c :: cs)).reserved 0 s, r ∈ (abi.withConsts (c :: cs)).reserved n s := by
      intro r hr; simp only [abi, Abi.withConsts, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact .inl hr
    refine ⟨⟨?_, hdrop, hheld, fun t ht => ⟨(hct t ht).1, (hct t ht).2.1, fun r hr => (hct t ht).2.2 r (hsub r hr)⟩, hal⟩,
      hrd, hwr, hpw, fun r hr => hres r (hsub r hr), hb, hp⟩
    exact abi_wf0_n _ s hw

/-- A contract that implies the one with no stack implies the one with `n`
bytes of stack, if that one can be met. -/
theorem implies_stack {n : Nat} {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withConsts (c :: cs)).ptrBits} {wa : Bool}
    {leak : Option (Curry (sig.words (abi.withConsts (c :: cs)).ptrBits) (Mem → List Nat))} {k₀ : Contract isa}
    (h : k₀.Implies (sig.contract (abi.withConsts (c :: cs)) pre post wa 0 leak))
    (hsat : ∃ s, (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak).pre s) :
    k₀.Implies (sig.contract (abi.withConsts (c :: cs)) pre post wa n leak) :=
  ⟨fun s hs => h.pre s (pre_stack0_n hs), fun s s' hs hp => h.post s s' (pre_stack0_n hs) hp,
    fun s₁ s₂ h₁ h₂ hp => h.pub s₁ s₂ (pre_stack0_n h₁) (pre_stack0_n h₂) hp, hsat⟩

end NoAdx

end VG.Proof.Ecdsa.X86_64.P384

