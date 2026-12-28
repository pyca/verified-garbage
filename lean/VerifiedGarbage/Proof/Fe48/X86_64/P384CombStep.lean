module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombSel
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Digits
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms


/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's leaves from the scalar and the tables

The digits that the selection reads from the scalar's buffer (`ScalarOk`) are the comb's (`colEnt_eq`), and the limbs it
leaves are the entry's coordinate, or for a `y` its negation (`hd_of_out`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.CombStep

open VG VG.X86_64 VG.Proof.Weierstrass VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384.CombSel
open VG.Impl.Fe48.X86_64.P384.CombSel
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Weierstrass.Terms VG.Proof.Fe48.X86_64.P384Digits VG.Proof.Fe48.X86_64.P384Tree VG.Spec.Weierstrass
open VG.Proof.Mont (word off)

local notation "pp" => VG.Spec.P384.p

/-! ## The leaves' points from the digits -/

theorem idx_bits (b0 b1 b2 b3 b4 t : Bool) :
    ((b0 ^^ !t).toNat + 2 * (b1 ^^ !t).toNat + 4 * (b2 ^^ !t).toNat + 8 * (b3 ^^ !t).toNat) + 16 * (b4 ^^ !t).toNat =
      if t then 2 * (2 * (2 * (2 * (2 * 0 + b4.toNat) + b3.toNat) + b2.toNat) + b1.toNat) + b0.toNat
      else 2 ^ (6 - 1) - 1 - (2 * (2 * (2 * (2 * (2 * 0 + b4.toNat) + b3.toNat) + b2.toNat) + b1.toNat) + b0.toNat) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases t <;> decide

theorem colEnt_eq {X : BitVec 64} {B c t : Nat} (ht : t < 4) (hX : ∀ b < 24, X.getLsbD b = B.testBit (24 * c + b)) :
    colEnt X t = hIdx B 6 4 c t ∧ top X t = hTop B 6 4 c t := by
  have e : ∀ j < 6, X.getLsbD (4 * j + t) = B.testBit (c * 6 * 4 + t + j * 4) := fun j hj => by
    rw [hX _ (by omega)]; congr 1; omega
  have et : top X t = hTop B 6 4 c t := by
    unfold top hTop; rw [show 20 + t = 4 * 5 + t by omega, e 5 (by omega)]
  refine ⟨?_, et⟩
  unfold colEnt Ld eb
  rw [idx_bits, et]
  unfold hIdx hLow
  simp only [hornerS, hBitN]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.zero_mul, Nat.add_zero, Nat.one_mul]

/-! ## The slots' limbs -/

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

theorem toInt_small {x : BitVec 64} (h : x.toNat < 2 ^ 62) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- A slot's limbs, as the selection stores them: it holds the coordinate `z`, or `-z` where `n` for a `y`. -/
theorem hd_of_out {t : State} {al P a z : Nat} {n : Bool} {k : Nat} (ha : a < 2) (hz : z < pp)
    (hpl : ∀ j < 8, pl al t (P + j) k = (outV pp a z n j).toInt) :
    Hd al 8 t ⟨P, k, 1⟩ (if a = 0 then Fin.ofNat pp z else if n then -Fin.ofNat pp z else Fin.ofNat pp z) := by
  have hsm : ∀ j, (BitVec.ofNat 64 (lmb z j)).toNat = lmb z j := fun j =>
    Nat.mod_eq_of_lt (Nat.lt_trans (lmb_lt z j) (by decide))
  have htp : ∀ j < 8, (tpv pp j).toNat = (twoP pp).getD j 0 := fun j hj =>
    Nat.mod_eq_of_lt (Nat.lt_trans (tp_bd j hj).2 (by decide))
  have plain : (∀ j < 8, pl al t (P + j) k = (lmb z j : Int)) → Hd al 8 t ⟨P, k, 1⟩ (Fin.ofNat pp z) := fun hg =>
    ⟨fun j hj => by
      dsimp only; rw [hg j hj, show un 8 = 3 * 2 ^ 55 from rfl, show nn 8 = 0 from rfl]; have := lmb_lt z j
      constructor <;> omega,
     by rw [numL_congr8 hg, numL_lmb hz, ofI_natCast]⟩
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [ite_eq_left rfl]
    refine plain fun j hj => ?_
    rw [hpl j hj]; unfold outV
    rw [ite_eq_left rfl, toInt_small (by rw [hsm]; exact Nat.lt_trans (lmb_lt _ _) (by decide)), hsm]
  · rw [ite_eq_right (by decide)]
    cases hn : n
    · rw [ite_eq_right (by decide)]
      refine plain fun j hj => ?_
      rw [hpl j hj]; unfold outV
      rw [ite_eq_right (by decide), hn, ite_eq_right (by decide),
        toInt_small (by rw [hsm]; exact Nat.lt_trans (lmb_lt _ _) (by decide)), hsm]
    · rw [ite_eq_left rfl]
      have hg : ∀ j < 8, pl al t (P + j) k = ((twoP pp).getD j 0 : Int) - (lmb z j : Int) := fun j hj => by
        rw [hpl j hj]; unfold outV
        rw [ite_eq_right (by decide), hn, ite_eq_left rfl]
        have h1 := tp_bd j hj; have h2 := lmb_lt z j
        rw [toInt_small (by rw [BitVec.toNat_sub, htp j hj, hsm]; omega), BitVec.toNat_sub, htp j hj, hsm]
        omega
      refine ⟨fun j hj => ?_, ?_⟩
      · dsimp only; rw [hg j hj, show un 8 = 3 * 2 ^ 55 from rfl, show nn 8 = 0 from rfl]
        have := lmb_lt z j; have := tp_bd j hj; constructor <;> omega
      · rw [numL_congr8 hg]
        have e : numL (fun j => ((twoP pp).getD j 0 : Int) - (lmb z j : Int)) 8 = 0 + 2 * (pp : Int) - (z : Int) := by
          have h1 := numL_twoP; have h2 := numL_lmb hz
          rw [numL8] at h1 h2 ⊢; omega
        rw [e, ofI_sub, ofI_add_mul, show (0 : Int) = ((0 : Nat) : Int) from rfl, ofI_natCast, ofI_natCast]
        apply Fin.ext; simp only [Fin.sub_def, Fin.neg_def, Fin.val_ofNat, Nat.zero_mod, Nat.add_zero]

/-- The scalar's buffer: each comb's 24 bits of `B` in the low 24 bits of its quadword, 3 bytes apart. -/
def ScalarOk (m : Mem) (A : Addr) (B : Nat) : Prop :=
  ∀ c < 16, ∀ b < 24, (m.readW (A + BitVec.ofNat 64 (3 * c)) 64).getLsbD b = B.testBit (24 * c + b)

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
    show 3 * c + b / 8 = (24 * c + b) / 8 by omega, show b % 8 = (24 * c + b) % 8 by omega]

end

end VG.Proof.Fe48.X86_64.P384.CombStep
