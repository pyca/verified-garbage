module

public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Top
public import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
public import VerifiedGarbage.Proof.MlKem.X86_64.AddSub
public import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
public import VerifiedGarbage.Proof.MlKem.X86_64.VLanes
public import VerifiedGarbage.Impl.MlKem.X86_64.Ntt
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Mul
public import VerifiedGarbage.Impl.MlKem.X86_64.Arith
public import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Sound
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes

/-!
# ML-KEM on x86-64: sums of products in doublewords

`vpmaddwd` gives a coefficient of `BaseCaseMultiply` as a doubleword congruent
to it and less than `2q²` in magnitude (`RepD 2`); the `k ≤ 4` products of a
coefficient add up within `8q²` (`RepD.add`), and one Montgomery reduction of
the sum leaves a word congruent to the coefficient times `2⁻¹⁶`, within `q`
(`RepR 1`, `redD_rep`). The code with AVX2 and with AVX-512 both work so.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open W (montW caddW r2W qW qinvW)

/-! ## Words congruent to coefficients times `2⁻¹⁶` -/

/-- The word `w` times `2¹⁶` is congruent to `v` modulo `q`, and `w` is less
than `b · q` in magnitude. -/
def RepR (b : Nat) (w : BitVec 16) (v : Zq) : Prop :=
  -((b : Int) * 3329) < w.toInt ∧ w.toInt < (b : Int) * 3329 ∧ (w.toInt * 65536 - (v.val : Int)) % 3329 = 0

/-- The doubleword `x` is congruent to `v` modulo `q`, and less than
`b · q²` in magnitude. -/
def RepD (b : Nat) (x : BitVec 32) (v : Zq) : Prop :=
  -((b : Int) * 11082241) < x.toInt ∧ x.toInt < (b : Int) * 11082241 ∧ (x.toInt - (v.val : Int)) % 3329 = 0

theorem toInt_add32 {a b : BitVec 32} (h1 : -2147483648 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2147483648) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)

theorem toInt_sub32 {a b : BitVec 32} (h1 : -2147483648 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2147483648) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)

/-- The sum of two doublewords keeps their congruences, within the sum of
their bounds (at most `8q²`, so without overflow). -/
theorem RepD.add {b c : Nat} {x x' : BitVec 32} {v v' : Zq} (h : RepD b x v) (h' : RepD c x' v') (hbc : b + c ≤ 8) :
    RepD (b + c) (x + x') (v + v') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain hb : ((b + c : Nat) : Int) * 11082241 ≤ 88657928 := by
    have := Int.ofNat_le.mpr hbc; push_cast at this ⊢; omega_arith
  obtain S := toInt_add32 (a := x) (b := x') (by push_cast at hb; omega_arith) (by push_cast at hb; omega_arith)
  obtain hv : ((v + v').val : Int) = ((v.val + v'.val : Nat) : Int) % 3329 := by
    rw [val_add']; exact Int.natCast_emod _ _
  refine ⟨by rw [S]; push_cast; omega_arith, by rw [S]; push_cast; omega_arith, ?_⟩
  rw [S, hv]
  push_cast
  omega_arith

/-- A doubleword that fits a signed word, as that word. -/
theorem toInt_setWidth16 {y : BitVec 32} (h1 : -32768 ≤ y.toInt) (h2 : y.toInt < 32768) :
    (y.setWidth 16).toInt = y.toInt := by
  have hy := y.isLt
  rw [W.toInt16, BitVec.toNat_setWidth, show (2 : Nat) ^ 16 = 65536 from rfl]
  rw [W.toInt32] at h1 h2 ⊢
  by_cases c : y.toNat < 2147483648
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c)] at h1 h2 ⊢
    by_cases c2 : y.toNat % 65536 < 32768
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]; omega_using [h2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]; omega_using [h2, c2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at h1 h2 ⊢
    by_cases c2 : y.toNat % 65536 < 32768
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]; omega_using [h1, c2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]; omega_using [h1]

/-- The Montgomery reduction of `x`: `(x - (x q⁻¹ mod± 2¹⁶) q) / 2¹⁶`. -/
def redD (x : BitVec 32) : BitVec 32 :=
  (x - mulWordsSigned ((mulWordsSigned (x.extractLsb' 0 16) qinvW).extractLsb' 0 16) qW).sshiftRight 16

/-- The word that `packssdw` makes of `redD x` represents `v` times `2⁻¹⁶`
within `q`, for a doubleword `x ≡ v` less than `8q²` in magnitude. -/
theorem redD_rep {b : Nat} {x : BitVec 32} {v : Zq} (h : RepD b x v) (hb : b ≤ 8) :
    RepR 1 (satSignedWord (redD x)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain hb' : (b : Int) * 11082241 ≤ 88657928 := by have := Int.ofNat_le.mpr hb; omega_arith
  generalize hL : x.extractLsb' 0 16 = L
  obtain hL' := W.toInt_lo x
  rw [hL] at hL'
  generalize hT : (mulWordsSigned L qinvW).extractLsb' 0 16 = T
  obtain hT' := W.toInt_lo (mulWordsSigned L qinvW)
  rw [hT, W.toInt_mulWordsSigned, W.qinvW_toInt] at hT'
  obtain bT := W.toInt16_bounds T
  obtain eM : (mulWordsSigned T qW).toInt = T.toInt * 3329 := by rw [W.toInt_mulWordsSigned, W.qW_toInt]
  obtain S := toInt_sub32 (a := x) (b := mulWordsSigned T qW) (by rw [eM]; omega_arith) (by rw [eM]; omega_arith)
  rw [eM] at S
  obtain hc : (x.toInt - T.toInt * 3329) % 65536 = 0 := by omega_arith
  obtain eR : (redD x).toInt = (x.toInt - T.toInt * 3329) / 65536 := by
    rw [redD, hL, hT, BitVec.toInt_sshiftRight, S, Int.shiftRight_eq_div_pow,
      show ((2 ^ 16 : Nat) : Int) = 65536 from rfl]
  obtain r1 : -3329 < (redD x).toInt := by rw [eR]; omega_arith
  obtain r2 : (redD x).toInt < 3329 := by rw [eR]; omega_arith
  obtain eS : (satSignedWord (redD x)).toInt = (redD x).toInt := by
    rw [satSignedWord, ifn (by omega_using [r2]), ifn (by omega_using [r1])]
    exact toInt_setWidth16 (by omega_using [r1]) (by omega_using [r2])
  refine ⟨by rw [eS]; omega_using [r1], by rw [eS]; omega_using [r2], ?_⟩
  rw [eS, eR]
  omega_arith

/-! ## The SSE2 code of each lane -/

theorem dword_pmaddwd (a b : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .pmaddwd a b) i = mulWordsSigned (word a (2 * i)) (word b (2 * i)) +
      mulWordsSigned (word a (2 * i + 1)) (word b (2 * i + 1)) := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp [XBinOp.eval]

theorem dword_psrad (a : BitVec 128) (n : BitVec 8) {i : Nat} (hi : i < 4) :
    dword (XShiftOp.eval .psrad a n) i = (dword a i).sshiftRight (min n.toNat 32) := by
  rcases cases4 hi with rfl | rfl | rfl | rfl <;> simp [XShiftOp.eval]

theorem mulWordsSigned_zero (a : BitVec 16) : mulWordsSigned a 0 = 0 := by
  rw [mulWordsSigned, show (0 : BitVec 16).signExtend 32 = 0 from by decide]
  exact BitVec.mul_zero

end VG.Proof.MlKem.X86_64
