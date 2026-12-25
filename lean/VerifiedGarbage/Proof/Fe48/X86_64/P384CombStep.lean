module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombSel
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Digits
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Proof.Fe48.X86_64.P384TreeCode
public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombItems

-- separate module: the comb step's value, built in parallel with the checks of its items and of the code around it

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb step from the scalar and the tables

The selection (`CombSel.selCode`) leaves in the comb step's 32 input slots the leaves' points (`xS`): entry `colEnt`
of a table, its `y` negated where `negB`. Those are the multiples of `P` that the comb's digits give (`T_eq`), and the
slots' limbs are what the comb step's code takes (`sel_hd`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.CombStep

open VG VG.X86_64 VG.Proof.Weierstrass VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384.CombSel
open VG.Impl.Fe48.X86_64.P384.CombSel
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Weierstrass.Terms VG.Proof.Fe48.X86_64.P384Digits VG.Proof.Fe48.X86_64.P384Tree VG.Spec.Weierstrass
open VG.Proof.Mont (word off)
open VG.Impl.Fe48.X86_64.P384 (carI sqrI car2I mulI car2Z mulZ)
open VG.Impl.Fe48.X86_64.P384Tree (slotProg slotItems itemsCode)

local notation "pp" => VG.Spec.P384.p

/-! ## The leaves' points from the digits -/

theorem idx_bits (b0 b1 b2 b3 b4 t : Bool) :
    ((b0 ^^ !t).toNat + 2 * (b1 ^^ !t).toNat + 4 * (b2 ^^ !t).toNat + 8 * (b3 ^^ !t).toNat) + 16 * (b4 ^^ !t).toNat =
      if t then 2 * (2 * (2 * (2 * (2 * 0 + b4.toNat) + b3.toNat) + b2.toNat) + b1.toNat) + b0.toNat
      else 2 ^ (6 - 1) - 1 - (2 * (2 * (2 * (2 * (2 * 0 + b4.toNat) + b3.toNat) + b2.toNat) + b1.toNat) + b0.toNat) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases t <;> decide

theorem colEnt_eq {X : BitVec 64} {B c q : Nat} (hq : q < 8) (hX : ∀ b < 48, X.getLsbD b = B.testBit (48 * c + b)) :
    colEnt X q = hIdx B 6 8 c (tq q) ∧ top X q = hTop B 6 8 c (tq q) := by
  have ht := tq_lt q hq
  have e : ∀ j < 6, X.getLsbD (8 * j + tq q) = B.testBit (c * 6 * 8 + tq q + j * 8) := fun j hj => by
    rw [hX _ (by omega)]; congr 1; omega
  have et : top X q = hTop B 6 8 c (tq q) := by
    unfold top hTop; rw [show 40 + tq q = 8 * 5 + tq q by omega, e 5 (by omega)]
  refine ⟨?_, et⟩
  unfold colEnt Ld eb
  rw [idx_bits, et]
  unfold hIdx hLow
  simp only [hornerS, hBitN]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.zero_mul, Nat.add_zero, Nat.one_mul]

theorem tq_sgn : ∀ i < 16, ∀ k < 4, tq (4 * (i / 8) + k) = i / 8 + 2 * k ∧
    sgnQ.getD (4 * (i / 8) + k) false = ((k != 1) != decide (8 ≤ i)) := by decide

theorem leaf_eq {X : BitVec 64} {B i k : Nat} (hi : i < 16) (hk : k < 4)
    (hX : ∀ b < 48, X.getLsbD b = B.testBit (48 * (i % 8) + b)) :
    wsum B (W.leaf k i) = (if negB X (4 * (i / 8) + k) then -1 else 1) * hVal 6 8 (i % 8) (colEnt X (4 * (i / 8) + k)) := by
  obtain ⟨et, es⟩ := tq_sgn i hi k hk
  obtain ⟨ec, etop⟩ := colEnt_eq (q := 4 * (i / 8) + k) (by omega) hX
  rw [wsum_leaf, hDig_eq (by decide), ec, ← et]
  unfold negB W.sgn
  rw [etop, es]
  cases hTop B 6 8 (i % 8) (tq (4 * (i / 8) + k)) <;> cases ((k != 1) != decide (8 ≤ i)) <;> simp

theorem T_eq {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HambOk C P 8 6 8 tbl)
    {E₀ : Nat → Nat → Fe C} {X : BitVec 64} {B i k : Nat} (hi : i < 16) (hk : k < 4)
    (hX : ∀ b < 48, X.getLsbD b = B.testBit (48 * (i % 8) + b))
    (hx : E₀ (2 * i) k = Fin.ofNat C.p (combAt tbl (i % 8) (colEnt X (4 * (i / 8) + k))).1)
    (hy : E₀ (2 * i + 1) k = if negB X (4 * (i / 8) + k) then -Fin.ofNat C.p (combAt tbl (i % 8) (colEnt X (4 * (i / 8) + k))).2
      else Fin.ofNat C.p (combAt tbl (i % 8) (colEnt X (4 * (i / 8) + k))).2) :
    CVP.T E₀ k i = zmul (wsum B (W.leaf k i)) P := by
  have he := hO.entry (i % 8) (by omega) _ (colEnt_lt X (4 * (i / 8) + k))
  rw [leaf_eq hi hk hX, CVP.T, hx, hy]
  cases negB X (4 * (i / 8) + k)
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, he]; rfl
  · simp only [↓reduceIte, Int.neg_one_mul, zmul_neg, he]; rfl


/-! ## The slots' limbs -/

def lmb (z j : Nat) : Nat := z / 2 ^ (48 * j) % 2 ^ 48

theorem numL8 (f : Nat → Int) : numL f 8 =
    f 0 + 2 ^ 48 * (f 1 + 2 ^ 48 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 48 * (f 4 + 2 ^ 48 * (f 5 + 2 ^ 48 * (f 6 + 2 ^ 48 * (f 7 + 2 ^ 48 * 0))))))) := rfl

theorem lmb_succ (z j : Nat) : lmb z (j + 1) = lmb (z / 2 ^ 48) j := by
  unfold lmb; rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem lmb_zero (z : Nat) : lmb z 0 = z % 2 ^ 48 := by simp [lmb]

theorem p_le8 : VG.Spec.P384.p ≤ 2 ^ 48 * 2 ^ 48 * 2 ^ 48 * 2 ^ 48 * 2 ^ 48 * 2 ^ 48 * 2 ^ 48 * 2 ^ 48 := by decide +kernel

theorem numL_lmb {z : Nat} (hz : z < VG.Spec.P384.p) : numL (fun j => (lmb z j : Int)) 8 = z := by
  have h8 : z / 2 ^ 48 / 2 ^ 48 / 2 ^ 48 / 2 ^ 48 / 2 ^ 48 / 2 ^ 48 / 2 ^ 48 < 2 ^ 48 := by
    have e := Nat.two_pow_pos 48
    rw [Nat.div_lt_iff_lt_mul e, Nat.div_lt_iff_lt_mul e, Nat.div_lt_iff_lt_mul e, Nat.div_lt_iff_lt_mul e,
      Nat.div_lt_iff_lt_mul e, Nat.div_lt_iff_lt_mul e, Nat.div_lt_iff_lt_mul e]
    exact Nat.lt_of_lt_of_le hz p_le8
  rw [numL8]; simp only [lmb_succ, lmb_zero]
  omega

theorem tp_bd : ∀ j < 8, 2 ^ 48 - 1 ≤ (twoP VG.Spec.P384.p).getD j 0 ∧ (twoP VG.Spec.P384.p).getD j 0 < 2 ^ 49 := by
  decide +kernel

theorem numL_twoP : numL (fun j => ((twoP VG.Spec.P384.p).getD j 0 : Int)) 8 = 2 * (VG.Spec.P384.p : Int) := by
  rw [numL8]; decide +kernel


theorem numL_congr8 {f g : Nat → Int} (h : ∀ j < 8, f j = g j) : numL f 8 = numL g 8 := by
  rw [numL8, numL8, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem lmb_lt (z j : Nat) : lmb z j < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)

/-- The offset of lane `k` of limb `j` of slot `v`, as the selection's stores place it. -/
theorem slot_off {al pS v j k : Nat} (hpS : 32 ≤ pS) (hv : v < 32) (hj : j < 8) (hk : k < 4) :
    al + 32 * (pS + 8 * v + j - 32) + 8 * k =
      VG.Impl.Fe48.X86_64.SlotProg.poff al pS + 512 * (v / 2 % 8) + qOff (8 * (v % 2) + j) (4 * (v / 16) + k) := by
  unfold qOff VG.Impl.Fe48.X86_64.SlotProg.poff
  rw [dst_eq (by omega)]
  have : v / 16 = 0 ∨ v / 16 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] <;> split <;> omega


/-- The tables' words: limb `j` of entry `e` of table `c`'s `x` in column `j`, of its `y` in column `8 + j`. -/
def TabOk (m : Mem) (T : Addr) (tbl : List (List (Nat × Nat))) : Prop :=
  ∀ c < 8, ∀ e < 32, ∀ j < 8, m.readW (T + BitVec.ofNat 64 (4096 * c + (256 * j + 8 * e))) 64 =
      BitVec.ofNat 64 (lmb (combAt tbl c e).1 j) ∧
    m.readW (T + BitVec.ofNat 64 (4096 * c + (256 * (8 + j) + 8 * e))) 64 = BitVec.ofNat 64 (lmb (combAt tbl c e).2 j)

/-- What slot `v` holds in lane `k` after the selection: leaf `v / 2`'s `x`, or its `y`, negated or not. -/
def xS (m : Mem) (A : Addr) (tbl : List (List (Nat × Nat))) (v k : Nat) : Fin pp :=
  let X := m.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64
  let pt := combAt tbl (v / 2 % 8) (colEnt X (4 * (v / 16) + k))
  if v % 2 = 0 then Fin.ofNat pp pt.1 else if negB X (4 * (v / 16) + k) then -Fin.ofNat pp pt.2 else Fin.ofNat pp pt.2

theorem toInt_small {x : BitVec 64} (h : x.toNat < 2 ^ 62) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- A slot's limbs, from the selection's words: it holds input `v`'s value `xS`. -/
theorem hd_of_pl {t : State} {al P : Nat} {s : State} {A T : Addr} {tbl : List (List (Nat × Nat))}
    (hT : TabOk s.mem T tbl) (hlt : ∀ c < 8, ∀ e < 32, (combAt tbl c e).1 < pp ∧ (combAt tbl c e).2 < pp)
    {v k : Nat}
    (hpl : ∀ j < 8, pl al t (P + j) k = (colV s.mem (T + BitVec.ofNat 64 (4096 * (v / 2 % 8))) (8 * (v % 2) + j)
      (colEnt (s.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64) (4 * (v / 16) + k))
      (negB (s.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64) (4 * (v / 16) + k)) (tpv pp (8 * (v % 2) + j - 8))).toInt) :
    Hd al 8 t ⟨P, k, 1⟩ (xS s.mem A tbl v k) := by
  have hc : v / 2 % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize hX : s.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64 = X at hpl
  have he := colEnt_lt X (4 * (v / 16) + k)
  obtain ⟨hl1, hl2⟩ := hlt _ hc _ he
  have hrd : ∀ j < 8, ∀ h < 2, s.mem.readW (T + BitVec.ofNat 64 (4096 * (v / 2 % 8)) +
      BitVec.ofNat 64 (256 * (8 * h + j) + 8 * colEnt X (4 * (v / 16) + k))) 64 =
      BitVec.ofNat 64 (lmb (if h = 0 then (combAt tbl (v / 2 % 8) (colEnt X (4 * (v / 16) + k))).1
        else (combAt tbl (v / 2 % 8) (colEnt X (4 * (v / 16) + k))).2) j) := fun j hj h hh => by
    rw [ofNat_add_ofNat]
    obtain ⟨t1, t2⟩ := hT _ hc _ he j hj
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simpa using t1
    · simpa [Nat.add_comm] using t2
  have hsm : ∀ z j, (BitVec.ofNat 64 (lmb z j)).toNat = lmb z j := fun z j =>
    Nat.mod_eq_of_lt (Nat.lt_trans (lmb_lt z j) (by decide))
  unfold xS
  simp only [hX]
  generalize combAt tbl (v / 2 % 8) (colEnt X (4 * (v / 16) + k)) = pt at hrd hl1 hl2
  rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with h2 | h2
  · -- an `x`
    have hg : ∀ j < 8, pl al t (P + j) k = (lmb pt.1 j : Int) := fun j hj => by
      rw [hpl j hj, h2]; unfold colV
      rw [ite_eq_left (by omega), show 8 * 0 + j = j by omega]
      have := hrd j hj 0 (by decide)
      rw [show 8 * 0 + j = j by omega, ite_eq_left rfl] at this
      rw [this, toInt_small (by rw [hsm]; exact Nat.lt_trans (lmb_lt _ _) (by decide)), hsm]
    refine ⟨fun j hj => ?_, ?_⟩
    · dsimp only; rw [hg j hj, show un 8 = 3 * 2 ^ 55 from rfl, show nn 8 = 0 from rfl]; have := lmb_lt pt.1 j; constructor <;> omega
    · rw [ite_eq_left h2, numL_congr8 hg, numL_lmb hl1, ofI_natCast]
  · -- a `y`
    have hy : ∀ j < 8, s.mem.readW (T + BitVec.ofNat 64 (4096 * (v / 2 % 8)) +
        BitVec.ofNat 64 (256 * (8 + j) + 8 * colEnt X (4 * (v / 16) + k))) 64 = BitVec.ofNat 64 (lmb pt.2 j) := fun j hj => by
      have := hrd j hj 1 (by decide)
      rwa [show 8 * 1 + j = 8 + j by omega, ite_eq_right (by decide)] at this
    have htp : ∀ j < 8, (tpv pp j).toNat = (twoP pp).getD j 0 := fun j hj =>
      Nat.mod_eq_of_lt (Nat.lt_trans (tp_bd j hj).2 (by decide))
    have hcol : ∀ j < 8, pl al t (P + j) k = (colV s.mem (T + BitVec.ofNat 64 (4096 * (v / 2 % 8))) (8 + j)
        (colEnt X (4 * (v / 16) + k)) (negB X (4 * (v / 16) + k)) (tpv pp j)).toInt := fun j hj => by
      rw [hpl j hj, h2, show 8 * 1 + j - 8 = j by omega, show 8 * 1 + j = 8 + j by omega]
    rw [ite_eq_right (by omega)]
    cases hn : negB X (4 * (v / 16) + k)
    · have hg : ∀ j < 8, pl al t (P + j) k = (lmb pt.2 j : Int) := fun j hj => by
        rw [hcol j hj]; unfold colV
        rw [ite_eq_right (by omega), hn, ite_eq_right (by decide), hy j hj,
          toInt_small (by rw [hsm]; exact Nat.lt_trans (lmb_lt _ _) (by decide)), hsm]
      refine ⟨fun j hj => ?_, ?_⟩
      · dsimp only; rw [hg j hj, show un 8 = 3 * 2 ^ 55 from rfl, show nn 8 = 0 from rfl]
        have := lmb_lt pt.2 j; constructor <;> omega
      · rw [ite_eq_right (by decide), numL_congr8 hg, numL_lmb hl2, ofI_natCast]
    · have hg : ∀ j < 8, pl al t (P + j) k = ((twoP pp).getD j 0 : Int) - (lmb pt.2 j : Int) := fun j hj => by
        rw [hcol j hj]; unfold colV
        rw [ite_eq_right (by omega), hn, ite_eq_left rfl, hy j hj]
        have h1 := tp_bd j hj; have h2 := lmb_lt pt.2 j
        rw [toInt_small (by rw [BitVec.toNat_sub, htp j hj, hsm]; omega), BitVec.toNat_sub, htp j hj, hsm]
        omega
      refine ⟨fun j hj => ?_, ?_⟩
      · dsimp only; rw [hg j hj, show un 8 = 3 * 2 ^ 55 from rfl, show nn 8 = 0 from rfl]
        have := lmb_lt pt.2 j; have := tp_bd j hj; constructor <;> omega
      · rw [ite_eq_left rfl, numL_congr8 hg]
        have e : numL (fun j => ((twoP pp).getD j 0 : Int) - (lmb pt.2 j : Int)) 8 = 0 + 2 * (pp : Int) - (pt.2 : Int) := by
          have h1 := numL_twoP; have h2 := numL_lmb hl2
          rw [numL8] at h1 h2 ⊢; omega
        rw [e, ofI_sub, ofI_add_mul, show (0 : Int) = ((0 : Nat) : Int) from rfl, ofI_natCast, ofI_natCast]
        apply Fin.ext; simp only [Fin.sub_def, Fin.neg_def, Fin.val_ofNat, Nat.zero_mod, Nat.add_zero]


theorem sel_hd {s t : State} {al pS : Nat} (hpS : 32 ≤ pS) {D A T : Addr} {tbl : List (List (Nat × Nat))}
    (hP : SelPost s A D T (VG.Impl.Fe48.X86_64.SlotProg.poff al pS) pp t) (hdi : s.gpr .rdi = D)
    (hT : TabOk s.mem T tbl) (hlt : ∀ c < 8, ∀ e < 32, (combAt tbl c e).1 < pp ∧ (combAt tbl c e).2 < pp)
    {v k : Nat} (hv : v < 32) (hk : k < 4) : Hd al 8 t ⟨pS + 8 * v, k, 1⟩ (xS s.mem A tbl v k) := by
  have hdi' : t.gpr .rdi = D := by rw [hP.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide), hdi]
  have hc : v / 2 % 8 < 8 := Nat.mod_lt _ (by decide)
  have hq : 4 * (v / 16) + k < 8 := by omega
  have hpl : ∀ j < 8, pl al t (pS + 8 * v + j) k = (colV s.mem (T + BitVec.ofNat 64 (4096 * (v / 2 % 8))) (8 * (v % 2) + j)
      (colEnt (s.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64) (4 * (v / 16) + k))
      (negB (s.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64) (4 * (v / 16) + k)) (tpv pp (8 * (v % 2) + j - 8))).toInt :=
      fun j hj => by
    rw [pl_slotA al t (by omega) k, hdi', slot_off hpS hv hj hk]
    have := hP.w (v / 2 % 8) hc (8 * (v % 2) + j) (by omega) (4 * (v / 16) + k) hq
    exact congrArg BitVec.toInt this
  exact hd_of_pl hT hlt hpl

/-! ## One input selected between the steps -/

theorem se_small {c : Nat} (hc : c < 2 ^ 31) : (BitVec.ofNat 32 c).signExtend 64 = BitVec.ofNat 64 c := by
  obtain hm : (BitVec.ofNat 32 c).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A selection item between the steps: slot `sl` holds input `v` after it, and the other slots what they held. -/
theorem sel_item_ok {P : Par} {pS S : Nat} {zs : List (Nat × Nat)} (hS : SlotsOk P 8 pS S zs) (hlim : ∀ b, P.lim b = 0)
    (hcb : P.cb ∉ pClob) {s₀ : State} {A T : Addr} {tbl : List (List (Nat × Nat))}
    (hW : s₀.wr = [⟨s₀.gpr .rdi, P.win⟩]) (h11 : s₀.gpr .r11 = A) (h9 : s₀.gpr .r9 = T)
    (hA : InRegions (s₀.rd ++ s₀.wr) A 50) (hKr : InRegions (s₀.rd ++ s₀.wr) (T + BitVec.ofNat 64 tablesSize) 896)
    (hC : ∀ i < 112, s₀.mem.readW (T + BitVec.ofNat 64 tablesSize + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 ((consts pp).getD i 0))
    (hT : InRegions (s₀.rd ++ s₀.wr) T 32768)
    (hTF : ∀ i < 32768 + 896, P.win ≤ Mont.ofs (s₀.gpr .rdi) (T + BitVec.ofNat 64 i))
    (hAF : ∀ i < 50, P.win ≤ Mont.ofs (s₀.gpr .rdi) (A + BitVec.ofNat 64 i))
    (hTab : TabOk s₀.mem T tbl) (hlt : ∀ c < 8, ∀ e < 32, (combAt tbl c e).1 < pp ∧ (combAt tbl c e).2 < pp)
    (hcs : ∀ o < S, ∀ i < P.cst.length, Mem.Sep (s₀.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.poff P.al (pS + 8 * o))) (32 * 8))
    {v sl : Nat} (hv : v < 32) (hsl : sl < S) {U : List (Option (List Nat))} (hU : U.length ≤ S) {x : Nat → Nat → Fin pp}
    {t : State} (h : IInv P pS s₀ t U x) :
    WP isa (.block (selItem P.al pS v sl)) t fun t' =>
      IInv P pS s₀ t' (U.set sl (some [1, 1, 1, 1])) fun q k => if q = sl then xS s₀.mem A tbl v k else x q k := by
  have gdi : t.gpr .rdi = s₀.gpr .rdi := h.1.gpr _ (by decide)
  have g9 : t.gpr .r9 = T := (h.1.gpr _ (by decide)).trans h9
  have g11 : t.gpr .r11 = A := (h.1.gpr _ (by decide)).trans h11
  have hc := h.1.ctx
  have hsm := hc.small
  obtain ⟨hof, hof2⟩ := hS.ofs hsl
  have hpS := hS.p
  generalize hD : s₀.gpr .rdi = D at hW hTF hAF hcs gdi
  generalize ho : VG.Proof.Fe48.X86_64.poff P.al (pS + 8 * sl) = o at hof hcs
  have ho' : VG.Impl.Fe48.X86_64.SlotProg.poff P.al (pS + 8 * sl) = o := by rw [← ho]; rfl
  have hoe : o = P.al + 32 * (pS + 8 * sl - 32) := by rw [← ho]; rfl
  have hout : ∀ a : Addr, (∀ i < 8, P.win ≤ Mont.ofs D (a + BitVec.ofNat 64 i)) → t.mem.readW a 64 = s₀.mem.readW a 64 :=
    fun a ha => Mem.readW_congr fun i hi => h.2 _ fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; rw [hD]; exact Or.inr (by have := ha i hi; dsimp only; omega)
  have hc8 : v / 2 % 8 < 8 := Nat.mod_lt _ (by decide)
  refine WP.mono (item_ok (s := t) (al := P.al) (pS := pS) (p := pp) (v := v) (sl := sl) (c := v / 2 % 8) (h := v / 2 / 8)
    (a := v % 2) (D := D) (S0 := A) (T := T) (K := T + BitVec.ofNat 64 tablesSize) (B := D) (o := o) (by omega) rfl rfl rfl hv
    (se_small (by rw [ho', hoe]; have := hS.small; omega)) gdi g11 g9 rfl (by rw [ho'])
    (by rw [h.1.rd, h.1.wr]; exact sub_in hA (by omega)) (by rw [h.1.rd, h.1.wr]; exact hKr)
    (fun i hi => by
      rw [hout _ fun j hj => by rw [ofNat_add_ofNat, ofNat_add_ofNat]; exact hTF _ (by unfold tablesSize; omega)]
      exact hC i hi)
    (by rw [h.1.rd, h.1.wr]; exact sub_in hT (by omega))
    (by
      rw [h.1.wr, hW]
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      unfold Region.Contains; dsimp only
      rw [VG.Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (fun i hi => Or.inr (by rw [ofNat_add_ofNat]; have := hTF (4096 * (v / 2 % 8) + i) (by omega); omega))) fun t' hp => ?_
  have gdi' : t'.gpr .rdi = D := (hp.gpr _ (by decide) (by decide) (by decide) (by decide)).trans gdi
  have gcb : t'.gpr P.cb = t.gpr P.cb := hp.gpr _ (fun e => hcb (by rw [e]; decide)) (fun e => hcb (by rw [e]; decide))
    (fun e => hcb (by rw [e]; decide)) (fun e => hcb (by rw [e]; decide))
  have hu : Unch (t.gpr .rdi) [(o, 256)] t.mem t'.mem := by rw [gdi]; exact hp.unch
  have hcs' : ∀ i < P.cst.length, Mem.Sep (t.gpr P.cb + BitVec.ofNat 64 (8 * i)) 8 (t.gpr .rdi + BitVec.ofNat 64 o) (32 * 8) :=
    fun i hi => by rw [h.1.gpr _ hcb, gdi, ← hD, ← ho]; rw [← hD] at hcs; exact hcs sl hsl i hi
  have hctx : Ctx P t' := ctx_of_cst hlim hc (gdi'.trans gdi.symm) gcb (hp.rd) (hp.wr) fun i hi => by
    rw [cst_unch hc (by omega) hcs' hu i hi, hc.cst i hi]
  refine ⟨⟨hctx, fun r hr => ?_, hp.rd.trans h.1.rd, hp.wr.trans h.1.wr, ⟨fun i us hi k hk => ?_⟩⟩, ?_⟩
  · simp only [pClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
    exact (hp.gpr r h1 h2 h3 h4).trans (h.1.gpr r (by simp [pClob, h1, h2, h3, h4, h5, h6]))
  · rw [List.getElem?_set] at hi
    by_cases e : sl = i
    · subst e
      have hlen : sl < U.length := by
        rcases Nat.lt_or_ge sl U.length with h' | h'
        · exact h'
        · rw [ite_eq_left rfl, ite_eq_right (by omega)] at hi; cases hi
      rw [ite_eq_left rfl, ite_eq_left hlen] at hi
      cases hi
      rw [ite_eq_left rfl]
      have h1 : [1, 1, 1, 1].getD k 0 = 1 := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
      rw [h1]
      refine hd_of_pl (s := s₀) hTab hlt fun j hj => ?_
      rw [pl_slotA _ _ (by omega), gdi',
        show P.al + 32 * (pS + 8 * sl + j - 32) + 8 * k = o + 32 * j + 8 * k by rw [← ho]; unfold VG.Proof.Fe48.X86_64.poff; omega]
      have hw := hp.w j hj k hk
      simp only [Mont.word, Mont.off] at hw
      rw [hw]
      have hX : t.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64 = s₀.mem.readW (A + BitVec.ofNat 64 (6 * (v / 2 % 8))) 64 :=
        hout _ fun i hi => by rw [ofNat_add_ofNat]; exact hAF _ (by omega)
      rw [hX, show v / 2 / 8 = v / 16 by omega]
      refine congrArg BitVec.toInt ?_
      rw [colV_congr (m := s₀.mem) (m' := t.mem) (fun e he => hout _ fun i hi => by
          rw [ofNat_add_ofNat, ofNat_add_ofNat]; exact hTF _ (by omega)) (colEnt_lt _ _) _ _]
      rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with e2 | e2
      · rw [e2]; exact colV_lo (by omega) _ _ _
      · rw [e2, show 8 * 1 + j - 8 = j by omega]
    · rw [ite_eq_right e] at hi
      rw [ite_eq_right (Ne.symm e)]
      have hil : i < S := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
      have hof3 := (hS.ofs hil).2
      refine Hd.congr (a := ⟨pS + 8 * i, k, us.getD k 0⟩) (a' := ⟨pS + 8 * i, k, us.getD k 0⟩) rfl (fun j hj => ?_)
        (h.1.sl.hd i us hi k hk)
      refine pl_unch (p := pS + 8 * i + j) (by omega) (gdi'.trans gdi.symm) hu ?_ (by omega) hk
      rw [← ho]; unfold VG.Proof.Fe48.X86_64.poff
      rcases Nat.lt_or_gt_of_ne e with e | e <;> [right; left] <;> omega
  · have h2 := h.2
    rw [hD] at h2 ⊢
    rw [gdi] at hu
    exact (h2.trans hu).cover fun w hw => ⟨(0, P.win), List.mem_singleton_self _, by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · dsimp only; omega⟩

/-- The comb step's items: the slots' invariant after them, the inputs selected from the tables as `xS`. -/
theorem items_code {s₀ : State} {A T : Addr} {tbl : List (List (Nat × Nat))}
    (hW : s₀.wr = [⟨s₀.gpr .rdi, parI.win⟩]) (h11 : s₀.gpr .r11 = A) (h9 : s₀.gpr .r9 = T)
    (hA : InRegions (s₀.rd ++ s₀.wr) A 50) (hKr : InRegions (s₀.rd ++ s₀.wr) (T + BitVec.ofNat 64 tablesSize) 896)
    (hC : ∀ i < 112, s₀.mem.readW (T + BitVec.ofNat 64 tablesSize + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 ((consts pp).getD i 0))
    (hT : InRegions (s₀.rd ++ s₀.wr) T 32768)
    (hTF : ∀ i < 32768 + 896, parI.win ≤ Mont.ofs (s₀.gpr .rdi) (T + BitVec.ofNat 64 i))
    (hAF : ∀ i < 50, parI.win ≤ Mont.ofs (s₀.gpr .rdi) (A + BitVec.ofNat 64 i))
    (hTab : TabOk s₀.mem T tbl) (hlt : ∀ c < 8, ∀ e < 32, (combAt tbl c e).1 < pp ∧ (combAt tbl c e).2 < pp)
    (hcs : ∀ o < 23, ∀ i < parI.cst.length, Mem.Sep (s₀.gpr parI.cb + BitVec.ofNat 64 (8 * i)) 8
      (s₀.gpr .rdi + BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.poff parI.al (32 + 8 * o))) (32 * 8))
    {x : Nat → Nat → Fin pp} {t : State} (h : IInv parI 32 s₀ t UI x) :
    WP isa (itemsCode 0 32 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) slotItems.1) t fun t' =>
      IInv parI 32 s₀ t' (iSlots UI itemsC) (iVals (xS s₀.mem A tbl) x itemsC) := by
  rw [← iCode_eq]
  have key : ∀ l, decide (IOk parI 8 23 [(5888, 32)] UI l) = true →
      WP isa (iCode parI.al 32 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) l) t fun t' =>
        IInv parI 32 s₀ t' (iSlots UI l) (iVals (xS s₀.mem A tbl) x l) := fun l hd =>
    iprog_ok prodsI narI (by decide) rfl slotsI (fun _ => rfl) (by decide) hW hcs
      (fun _ _ _ _ _ hv hsl hU h' => sel_item_ok slotsI (fun _ => rfl) (by decide) hW h11 h9 hA hKr hC hT hTF hAF hTab hlt
        hcs hv hsl hU h') l (of_decide_eq_true hd) (by decide) h
  exact key itemsC combOkI.2

/-! ## The comb step after the selection -/

open VG.Impl.Fe48.X86_64.SlotProg (progCode) in
/-- The bytes of the constants are apart from the 32 input slots, which the selection writes. -/
theorem slots_apart {D a : Addr}
    (hcs : ∀ o < 32, Mem.Sep a 8 (D + BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.poff 0 (135 + 8 * o))) (32 * 8)) :
    ∀ j < 8, Mont.ofs D (a + BitVec.ofNat 64 j) < VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 ∨
      VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 + 8192 ≤ Mont.ofs D (a + BitVec.ofNat 64 j) := by
  intro j hj
  simp only [VG.Impl.Fe48.X86_64.SlotProg.poff, Mont.ofs]
  by_contra hn
  have hd : 3296 ≤ (a + BitVec.ofNat 64 j - D).toNat ∧ (a + BitVec.ofNat 64 j - D).toNat < 3296 + 8192 := by omega
  refine hcs ((((a + BitVec.ofNat 64 j - D).toNat) - 3296) / 256) (by omega) (a + BitVec.ofNat 64 j) ?_ ?_
  · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hj
  · rw [Offset.lt_iff _ _ (by unfold VG.Proof.Fe48.X86_64.poff; omega)]
    unfold VG.Proof.Fe48.X86_64.poff; omega

theorem parC_cb : parC.cb = .r10 := rfl

theorem ctx_sel {s t : State} {A D T : Addr} (hP : SelPost s A D T (VG.Impl.Fe48.X86_64.SlotProg.poff 0 135) pp t)
    (hdi : s.gpr .rdi = D) (hc : Ctx parC s)
    (hcs : ∀ o < 39, ∀ i < parC.cst.length, Mem.Sep (s.gpr parC.cb + BitVec.ofNat 64 (8 * i)) 8
      (s.gpr .rdi + BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.poff parC.al (135 + 8 * o))) (32 * 8)) :
    Ctx parC t := by
  have gdi : t.gpr .rdi = s.gpr .rdi := hP.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have gcb : t.gpr parC.cb = s.gpr parC.cb := hP.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨fun d hd => by rw [gdi, hP.wr]; exact hc.win d hd, hc.small, fun _ d _ _ h => absurd h (by
      show ¬ d + 32 ≤ 0; omega), fun _ d _ _ h => absurd h (by show ¬ d + 32 ≤ 0; omega),
    fun d hd => by rw [gcb, hP.rd, hP.wr]; exact hc.crd d hd, fun d hd => by rw [gcb, gdi]; exact hc.csep d hd,
    fun i hi => ?_, hc.cb⟩
  rw [gcb, readW_unch hP.unch (slots_apart (fun o ho => by rw [← hdi]; exact hcs o (by omega) i hi))]
  exact hc.cst i hi

theorem U0_get {i : Nat} {us : List Nat} (h : U0[i]? = some (some us)) : i < 32 ∧ us = [1, 1, 1, 1] := by
  by_cases hi : i < 32
  · rw [U0, List.getElem?_append_left (by simpa using hi), List.getElem?_replicate, ite_eq_left hi] at h
    cases h; exact ⟨hi, rfl⟩
  · rw [U0, List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi), List.getElem?_replicate] at h
    simp only [List.length_replicate] at h
    split at h <;> cases h

/-- The selection, then the comb step's code: its slots hold what the comb step's program gives from the leaves'
points `xS`. -/
theorem step_ok {s : State} {bOff : Nat} {T K A : Addr} {tbl : List (List (Nat × Nat))}
    (hbo : (BitVec.ofNat 32 bOff).signExtend 64 = BitVec.ofNat 64 bOff)
    (hA0 : s.gpr .rdi + BitVec.ofNat 64 bOff = A) (hdx : s.gpr .rdx = T)
    (hK0 : T + BitVec.ofNat 64 tablesSize = K)
    (hA : InRegions (s.rd ++ s.wr) A 50) (hKr : InRegions (s.rd ++ s.wr) K 896)
    (hC : ∀ i < 112, s.mem.readW (K + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((consts pp).getD i 0))
    (hT : InRegions (s.rd ++ s.wr) T 32768)
    (hW : InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 (VG.Impl.Fe48.X86_64.SlotProg.poff 0 135)) 8192)
    (hTF : ∀ i < 32768, Mont.ofs (s.gpr .rdi) (T + BitVec.ofNat 64 i) < VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 ∨
      VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 + 8192 ≤ Mont.ofs (s.gpr .rdi) (T + BitVec.ofNat 64 i))
    (hKF : ∀ i < 896, Mont.ofs (s.gpr .rdi) (K + BitVec.ofNat 64 i) < VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 ∨
      VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 + 8192 ≤ Mont.ofs (s.gpr .rdi) (K + BitVec.ofNat 64 i))
    (hAF : ∀ i < 50, Mont.ofs (s.gpr .rdi) (A + BitVec.ofNat 64 i) < VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 ∨
      VG.Impl.Fe48.X86_64.SlotProg.poff 0 135 + 8192 ≤ Mont.ofs (s.gpr .rdi) (A + BitVec.ofNat 64 i))
    (hTab : TabOk s.mem T tbl) (hlt : ∀ c < 8, ∀ e < 32, (combAt tbl c e).1 < pp ∧ (combAt tbl c e).2 < pp)
    (hc : Ctx parC s)
    (hcs : ∀ o < 39, ∀ i < parC.cst.length, Mem.Sep (s.gpr parC.cb + BitVec.ofNat 64 (8 * i)) 8
      (s.gpr .rdi + BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.poff parC.al (135 + 8 * o))) (32 * 8)) :
    WP isa (.seq (selCode 0 135 bOff)
      (VG.Impl.Fe48.X86_64.SlotProg.progCode 0 135 (carI ++ sqrI) (car2I ++ mulI) slotProg.1)) s
      fun t => PInv parC 8 135 pClob s t (pSlots U0 stepsC) (pVals (xS s.mem A tbl) stepsC) := by
  subst hA0
  refine WP.seq (WP.mono (sel_ok (p := pp) (B := s.gpr .rdi) (o := VG.Impl.Fe48.X86_64.SlotProg.poff 0 135) (by decide)
    hbo (by decide) rfl hdx hK0 rfl hA hKr hC hT hW hTF hKF hAF) fun t hP => ?_)
  refine comb_code hcs _ ⟨ctx_sel hP rfl hc hcs, fun r hr => ?_, hP.rd, hP.wr, ⟨fun i us hi k hk => ?_⟩⟩
  · simp only [pClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hr
    exact hP.gpr r h1 h2 h3 h5 h4
  · obtain ⟨hi', rfl⟩ := U0_get hi
    have : [1, 1, 1, 1].getD k 0 = 1 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [this]
    exact sel_hd (by decide) hP rfl hTab hlt hi' hk

/-- The scalar's buffer: each table's 48 bits of `B` in the low 48 bits of its quadword, 6 bytes apart. -/
def ScalarOk (m : Mem) (A : Addr) (B : Nat) : Prop :=
  ∀ c < 8, ∀ b < 48, (m.readW (A + BitVec.ofNat 64 (6 * c)) 64).getLsbD b = B.testBit (48 * c + b)

attribute [local irreducible] VG.Spec.P384.p in
/-- The comb step's result from the selected leaves: `[k]G` in projective coordinates. -/
theorem step_val {P : Point Spec.P384.curve} (h : Half Spec.P384.curve P) (hordP : mul Spec.P384.curve.n P = .infinity)
    (ha : (Fin.ofNat Spec.P384.curve.p Spec.P384.curve.a : Fe Spec.P384.curve) = -3)
    (h2 : (2 : Fe Spec.P384.curve) ≠ 0) (hN : Spec.P384.curve.n ≤ 2 ^ 384) (hchk : W.combOk Spec.P384.curve.n = true)
    {tbl : List (List (Nat × Nat))} (hO : HambOk Spec.P384.curve P 8 6 8 tbl) {m : Mem} {A : Addr} {k : Nat}
    (hk0 : 0 < k) (hk : k < Spec.P384.curve.n) (hS : ScalarOk m A (k + (2 ^ 384 - 1 - Spec.P384.curve.n) / 2)) :
    (∀ j < 3, pVals (xS m A tbl) stepsC 35 j = (CV.fin (xS m A tbl)).getD j 0) ∧
    ∃ W : Fe Spec.P384.curve, W ≠ 0 ∧ CV.fin (xS m A tbl) =
      [afx (mul k (G Spec.P384.curve)) * W, afy (mul k (G Spec.P384.curve)) * W, W] ∧
      mul k (G Spec.P384.curve) = .affine (afx (mul k (G Spec.P384.curve))) (afy (mul k (G Spec.P384.curve))) := by
  refine ⟨comb_val (xS m A tbl) (xS m A tbl) fun _ _ _ _ => rfl, comb_result h hordP ha h2 hN hchk hk0 hk ?_⟩
  intro l hl i hi
  refine T_eq hO hi hl (hS _ (Nat.mod_lt _ (by decide))) ?_ ?_
  · unfold xS
    rw [show 2 * i / 2 = i by omega, show 2 * i / 16 = i / 8 by omega, ite_eq_left (by omega)]; rfl
  · unfold xS
    rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) / 16 = i / 8 by omega, ite_eq_right (by omega)]; rfl

attribute [local irreducible] VG.Spec.P384.p in
/-- The items' result from the selected leaves: `[k]G` in projective coordinates. -/
theorem items_val {P : Point Spec.P384.curve} (h : Half Spec.P384.curve P) (hordP : mul Spec.P384.curve.n P = .infinity)
    (ha : (Fin.ofNat Spec.P384.curve.p Spec.P384.curve.a : Fe Spec.P384.curve) = -3)
    (h2 : (2 : Fe Spec.P384.curve) ≠ 0) (hN : Spec.P384.curve.n ≤ 2 ^ 384) (hchk : W.combOk Spec.P384.curve.n = true)
    {tbl : List (List (Nat × Nat))} (hO : HambOk Spec.P384.curve P 8 6 8 tbl) {m : Mem} {A : Addr} {k : Nat}
    (hk0 : 0 < k) (hk : k < Spec.P384.curve.n) (hS : ScalarOk m A (k + (2 ^ 384 - 1 - Spec.P384.curve.n) / 2))
    (x : Nat → Nat → Fe Spec.P384.curve) :
    (∀ j < 3, iVals (xS m A tbl) x itemsC 21 j = (CV.fin (xS m A tbl)).getD j 0) ∧
    ∃ W : Fe Spec.P384.curve, W ≠ 0 ∧ CV.fin (xS m A tbl) =
      [afx (mul k (G Spec.P384.curve)) * W, afy (mul k (G Spec.P384.curve)) * W, W] ∧
      mul k (G Spec.P384.curve) = .affine (afx (mul k (G Spec.P384.curve))) (afy (mul k (G Spec.P384.curve))) :=
  ⟨comb_valI (xS m A tbl) x, (step_val h hordP ha h2 hN hchk hO hk0 hk hS).2⟩

/-! ## The scalar's buffer from its words -/

section
open VG.Proof.Mont (wordsVal)

theorem read_bit (m : Mem) : ∀ (n : Nat) (a : Addr) (i : Nat), i < 8 * n →
    (m.read a n).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)
  | 0, _, _, h => absurd h (by omega)
  | n + 1, a, i, h => by
    simp only [Mem.read]
    rw [BitVec.getLsbD_append]
    by_cases hi : i < 8
    · rw [ite_eq_left hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; simp
    · rw [ite_eq_right hi, read_bit m n (a + 1) (i - 8) (by omega), show (1 : Addr) = BitVec.ofNat 64 1 from rfl,
        ofNat_add_ofNat, show 1 + (i - 8) / 8 = i / 8 by omega, show (i - 8) % 8 = i % 8 by omega]

theorem readW_bit (m : Mem) (a : Addr) {b : Nat} (hb : b < 64) :
    (m.readW a 64).getLsbD b = (m (a + BitVec.ofNat 64 (b / 8))).getLsbD (b % 8) := by
  rw [Mem.readW, BitVec.getLsbD_setWidth, read_bit m 8 a b (by omega)]; simp [hb]

theorem wordsVal_bit (m : Mem) (base : Addr) : ∀ (k d P : Nat), P < 64 * k →
    (wordsVal m base d k).testBit P = (m (off base d + BitVec.ofNat 64 (P / 8))).getLsbD (P % 8)
  | 0, _, _, h => absurd h (by omega)
  | k + 1, d, P, h => by
    simp only [wordsVal]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (BitVec.isLt _)]
    by_cases hP : P < 64
    · rw [ite_eq_left hP, BitVec.testBit_toNat, Mont.word, readW_bit m _ hP]
    · rw [ite_eq_right hP, wordsVal_bit m base k (d + 8) (P - 64) (by omega)]
      simp only [off, ofNat_add_ofNat]
      rw [show d + 8 + (P - 64) / 8 = d + P / 8 by omega, show (P - 64) % 8 = P % 8 by omega]

/-- The recoded scalar's seven words at `d` give the selection's buffer. -/
theorem scalarOk_of_words {m : Mem} {base : Addr} {d B : Nat} (h : wordsVal m base d 7 = B) :
    ScalarOk m (off base d) B := by
  intro c hc b hb
  rw [readW_bit m _ (by omega), ← h, wordsVal_bit m base 7 d _ (by omega), ofNat_add_ofNat,
    show 6 * c + b / 8 = (48 * c + b) / 8 by omega, show b % 8 = (48 * c + b) % 8 by omega]

end

end VG.Proof.Fe48.X86_64.P384.CombStep
