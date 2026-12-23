module

public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb4
import VerifiedGarbage.Proof.P384.HCombK1
import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P384.Comb7
import VerifiedGarbage.Proof.P384.Comb7Shape
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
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

/-! ## The signed comb (`p384xs`) -/

open VG.Proof.Fe48.X86_64.P384.HComb4 (HTab4 TabRep colsVal)

theorem p384xs_C : p384xs.C = p384.C := rfl
theorem p384xs_n : p384xs.n = p384.n := rfl

theorem p384xs_combConsts : p384xs.combConsts = [("VG_P384_HCOMB64", p384sW)] := by
  have e := p384s_combConsts
  unfold Cfg.combConsts Cfg.combWords Cfg.R at e ⊢
  rw [show p384xs.comb = p384s.comb from rfl, show p384xs.gtab = p384s.gtab from rfl, show p384xs.C = p384s.C from rfl,
    show p384xs.n = p384s.n from rfl]
  exact e

theorem p384xs_ok (hI : InvSounds) : CfgOk p384xs where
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
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    InvOk.ofMod (by decide +kernel) (by decide)⟩
  inv_n _ := ⟨@hI _ p384xs.C.n_ne_zero Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ h => by cases h
  am3 := by unfold AM3; decide +kernel
  even _ := by decide

theorem preXS_of {s : State} (h : signX86_64S.pre s) : Pre p384xs s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384xs_combConsts, show p384xs.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, ?_⟩
  rw [TblsHeld, p384xs_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

private theorem colsVal_of_shifts (m : Mem) (T : Addr) : ∀ (d n x : Nat), x < 2 ^ (64 * n) →
    (∀ j < n, m.readW (T + BitVec.ofNat 64 (d + 256 * j)) 64 = BitVec.ofNat 64 (x >>> (64 * j))) → colsVal m T d n = x
  | _, 0, x, hx, _ => by simp only [Nat.mul_zero, Nat.pow_zero] at hx; simp only [colsVal]; omega
  | d, n + 1, x, hx, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero] at h0
    have hr := colsVal_of_shifts m T (d + 256) n (x >>> 64) (by
        rw [Nat.shiftRight_eq_div_pow]
        rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add] at hx
        exact Nat.div_lt_of_lt_mul hx) fun j hj => by
      rw [show d + 256 + 256 * j = d + 256 * (j + 1) by omega, h (j + 1) (by omega), ← Nat.shiftRight_add,
        show 64 + 64 * j = 64 * (j + 1) by omega]
    rw [colsVal, hr, h0, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := Nat.mod_add_div x (2 ^ 64)
    omega

/-- Word `j` of column `c` of table `t`: word `c mod n` of the entry's `x` (`c < n`) or `y`. -/
private theorem tcombWordsCols_getD {n H J : Nat} {tbl : List (List (Nat × Nat))} (hJ : tbl.length = J)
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

/-- The tables stored by columns, readable and away from the working space. -/
theorem htab4_of {base T : Addr} {s : State} (hs : s.syms "VG_P384_HCOMB64" = T) (hT : TblMem s T (tcombWordsCols 6 Impl.P384.hcomb64))
    (hlen : (tcombWordsCols 6 Impl.P384.hcomb64).length = 6144)
    (hout : ∀ i < (tcombWordsCols 6 Impl.P384.hcomb64).length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    HTab4 base T s := by
  rw [hlen] at hout
  refine ⟨hs, by have := hT.rd; rw [hlen] at this; exact this, fun i hi => ?_⟩
  have := hout (i / 8) (by omega) (i % 8) (by omega)
  rw [Offset.add_add, Nat.div_add_mod] at this
  exact this

/-- Their entries, plain: entry `e` of comb `c` is `[hVal 6 4 c e]P`. -/
theorem tabRep_of (hL : Law Spec.P384.curve) {T : Addr} {s : State} (hT : TblMem s T (tcombWordsCols 6 Impl.P384.hcomb64))
    (hlen : (tcombWordsCols 6 Impl.P384.hcomb64).length = 6144) : TabRep s.mem T (ptN Cv Proof.P384.hcomb64P) := fun c hc e he => by
  have hok := Proof.P384.hcomb64Ok hL
  have hp : p < 2 ^ (64 * 6) := by decide +kernel
  have hlt := hok.lt c hc e (show e < 2 ^ (6 - 1) from he)
  have wd : ∀ k < 12, s.mem.readW (T + BitVec.ofNat 64 (3072 * c + 8 * e + 256 * k)) 64 =
      wordOf (if k < 6 then (combAt Impl.P384.hcomb64 c e).1 else (combAt Impl.P384.hcomb64 c e).2) (k % 6) := fun k hk => by
    have := hT.val (c * (2 * 6 * 32) + (k * 32 + e)) (by rw [hlen]; omega)
    rw [tcombWordsCols_getD hok.len (fun c hc => hok.lenH c hc) hc (by omega) he] at this
    rw [← this]
    exact congrArg (fun x => s.mem.readW (T + BitVec.ofNat 64 x) 64) (by omega)
  have cx := colsVal_of_shifts s.mem T (3072 * c + 8 * e) 6 _ (Nat.lt_trans hlt.1 hp) fun k hk => by
    rw [wd k (by omega), ite_eq_left hk, Nat.mod_eq_of_lt hk]; rfl
  have cy := colsVal_of_shifts s.mem T (3072 * c + 8 * e + 1536) 6 _ (Nat.lt_trans hlt.2 hp) fun k hk => by
    rw [show 3072 * c + 8 * e + 1536 + 256 * k = 3072 * c + 8 * e + 256 * (6 + k) by omega, wd (6 + k) (by omega),
      ite_eq_right (by omega), show (6 + k) % 6 = k by omega]; rfl
  rw [cx, cy, hok.entry c hc e (show e < 2 ^ (6 - 1) from he)]
  exact rep_affine' hL _ _

/-- The comb's tables at `VG_P384_HCOMB64`, by columns, plain. -/
theorem wordsP : p384xs.combWords p384h4.d = tcombWordsCols 6 Impl.P384.hcomb64 := by
  exact VG.Proof.Ecdsa.X86_64.combWords_cols (c := p384xs) rfl p384h4.d

theorem k1_eq : VG.Proof.P384.hk64 = Impl.Fe48.X86_64.P384.HComb.k1 := by decide +kernel

theorem fix_ok (hL : Law Spec.P384.curve) : ∀ f ∈ Impl.Fe48.X86_64.P384.HComb.fix,
    f.1 < p384xs.C.n ∧ f.2.1 < p384xs.C.p ∧ f.2.2 < p384xs.C.p ∧ mul f.1 (G p384xs.C) = ptN p384xs.C f.2 := fun f hf => by
  simp only [Impl.Fe48.X86_64.P384.HComb.fix, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P384.mulK1 hL⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P384.mulNK1 hL⟩

/-- What `vg_p384_mul_base_ifma` writes: the comb's, the slots of the
results it sets after it, and where it keeps the callee-saved registers. -/
abbrev mbWS : List (Nat × Nat) := (1456, 48) :: VG.Proof.Fe48.X86_64.P384.HComb4.fW4 ++ slW p384xs [DX, DY, TX, TY, TZ, RX, RY, RZ]

theorem fixed_mbWS : FixedOk p384xs mbWS := by unfold FixedOk; decide

theorem n6S : p384xs.n = 6 := rfl

theorem saved_atS : ∀ q ∈ p384xs.mulBaseSaved, 1456 ≤ q.2 ∧ q.2 + 8 ≤ 1504 := by decide

theorem mulBaseIfma_gMul (hI : InvSounds) (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) :
    GMul p384xs true mulBaseP384Ifma.inline mbWS := by
  have hc := (p384xs_ok hI).toBaseCfgOk
  refine ⟨fixed_mbWS, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of_gtab (d := p384h4.d) rfl hp hS.rd hS.unch
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hS.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi p384xs.mulBaseSaved ++ [.movqR .rsi .xmm10])) (.seq (Impl.Fe48.X86_64.P384.HComb4.comb4 p384xs.MP').inline
    (.block (Impl.Fe48.X86_64.P384.HComb.fix.flatMap p384xs.hfixOne ++ Spill.restoreCode .rdi p384xs.mulBaseSaved)))) s _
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
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (tcombWordsCols 6 Impl.P384.hcomb64).length = 6144 := by decide +kernel
  rw [wordsP] at hTM₁ hout
  have hk : wordsVal s₁.mem base 1552 6 = kv p384xs s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  have hT6 := Proof.P384.hcomb64Ok hL
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P384.HComb4.comb4_ok ⟨rfl, rfl, rfl⟩ hs₁ (modP_of hc F₁.mp)
    (htab4_of (by rw [sy₁]; rfl) hTM₁ hlen hout) (tabRep_of hL hTM₁ hlen)
    hL (p384xs_ok hI).am3 hO hT6.onP (fun h => by unfold ptN at h; cases h) hT6.dbl hT6.ord hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  rw [k1_eq] at R₂
  have hs₂ : Scr s₂ base size := hs₁.of_keepRegs K₂ (by decide)
  have hk₂ : wordsVal s₂.mem base (p384xs.sl K) p384xs.n = kv p384xs s₀ := (U₂.wordsVal (by decide) (by decide)).trans hk
  rw [WP.block_append_iff]
  refine WP.mono (hfixes_ok hc hL (Q := 0 < kv p384xs s₀ ∧ kv p384xs s₀ ≠ Impl.Fe48.X86_64.P384.HComb.k1 ∧
      kv p384xs s₀ ≠ Spec.P384.curve.n - Impl.Fe48.X86_64.P384.HComb.k1) _ (fix_ok hL) hs₂ hk₂ L₂ fun hkn ⟨q0, q1, q2⟩ => by
    have := R₂ q0 hkn q1 q2
    rw [← tm6 (s := s₂) n6S, ← tm6 (s := s₂) n6S, ← tm6 (s := s₂) n6S] at this
    exact this) fun s₃ ⟨K₃, U₃, L₃, R₃⟩ => ?_
  have U₂₃ : Unch base mbWS s.mem s₃.mem := ((U₁.trans U₂).trans U₃).cover (by decide)
  have sv₃ : Spill.Saved s₃.mem base s.gpr p384xs.mulBaseSaved := fun q hq => by
    have := saved_atS q hq
    refine (U₃.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans
      ((U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq))
    · have ap : 1504 ≤ w.1 ∨ w.1 + w.2 ≤ 1456 := (by decide : ∀ w ∈ slW p384xs [DX, DY, TX, TY, TZ, RX, RY, RZ], 1504 ≤ w.1 ∨ w.1 + w.2 ≤ 1456) w hw
      omega_using [ap, this]
    · have ap : 1504 ≤ w.1 ∨ w.1 + w.2 ≤ 1456 := (by decide : ∀ w ∈ VG.Proof.Fe48.X86_64.P384.HComb4.fW4, 1504 ≤ w.1 ∨ w.1 + w.2 ≤ 1456) w hw
      omega_using [ap, this]
  have K₂₃ : KeepRegs (.rbp :: powClob 6) s₁ s₃ := K₂.trans (K₃.mono (by decide))
  have rdi₃ : s₃.gpr .rdi = base := by rw [K₂₃.gpr _ (by decide), g₁ _ (by decide), hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi p384xs.mulBaseSaved s.gpr s₃ (by decide) (fun q hq => ?_) (by rw [rdi₃]; exact sv₃))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₃, K₂₃.wr, wr₁]
    have := saved_atS q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂₃.rd, rd₁], by rw [wrs, K₂₃.wr, wr₁]⟩, by rw [ms]; exact U₂₃,
    by rw [ms]; exact M₂.unch U₃ (by decide) hn, by rw [ms]; exact L₃, fun h h' => ?_⟩
  · by_cases h : r ∈ p384xs.mulBaseSaved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂₃.gpr r (fun hm => (List.mem_cons.mp hm).elim (fun e => h (e ▸ by decide)) hr),
        g₁ r (by rintro rfl; exact hr (by decide))]
  · have := R₃ h' (by
      by_cases e1 : kv p384xs s₀ = Impl.Fe48.X86_64.P384.HComb.k1
      · exact .inr ⟨_, List.mem_cons_self .., e1.symm⟩
      · by_cases e2 : kv p384xs s₀ = Spec.P384.curve.n - Impl.Fe48.X86_64.P384.HComb.k1
        · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), e2.symm⟩
        · exact .inl ⟨h, e1, e2⟩)
    have e (x : Nat) : tmv p384xs.C p384xs.n base s' x = tmv p384xs.C p384xs.n base s₃ x := by unfold tmv; rw [ms]
    rw [e, e, e]
    exact this
/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_ifma : signP384Ifma.InlineOkN 2 = true := by lit_decide

theorem sign_inlineAll_ifma : (signP384Ifma.joinCallsTo "vg_divsteps14").inlineAll = signP p384xs mulBaseP384Ifma.inline := by kernel_rfl

private theorem sign_parkP_ifma : parkP (signP384Ifma.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

private theorem sign_tailXP_ifma : tailXP (signP384Ifma.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem sign_x86_ifma (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64S.pre s) :
    ∃ t s', Exec isa signP384Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okV (p384xs_ok hI).toBaseCfgOk hL (mulBaseIfma_gMul hI hL hO)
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

theorem sign_ct_ifma : ConstantTime isa signX86_64S.pre signX86_64S.pub signP384Ifma := by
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

/-- `sign_call_x86` with AVX512_IFMA. -/
theorem sign_call_x86_ifma (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (s : State) (hs : signX86_64S.pre s) (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signP384Ifma s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' :=
  ok_of_inlineAll (k := signX86_64S) sign_inlineOk_ifma (by decide) (sign_x86_ifma hL hO hI)
    (fun s b hv u hs hc hp => post_patchS s b hv u hs hc hp) s ⟨hs, hc⟩

end VG.Proof.Ecdsa.X86_64.P384

