module

public import VerifiedGarbage.Impl.MlKem.X86_64.Ntt
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx
public import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Mul
public import VerifiedGarbage.Impl.MlKem.X86_64.Arith
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Sound
public import VerifiedGarbage.Proof.MlKem.Blocks
public import VerifiedGarbage.Proof.MlKem.X86_64.VLay

/-! ### `MlKem.X86_64.NttR.Step`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: words of permutations
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.NttR

open VG VG.X86_64 VG.Impl.MlKem.X86_64

/-! ## Words of the permutations -/

theorem word_cat (a b : BitVec 64) {i : Nat} (hi : i < 8) :
    word (a ++ b) i = (if i < 4 then b else a).extractLsb' (16 * (i % 4)) 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  split
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega_arith : i < 4))]
    exact congrArg _ (by omega_arith)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith : ¬ i < 4))]
    exact congrArg _ (by omega_arith)

end VG.Proof.MlKem.X86_64.NttR

end

end

/-! ### `MlKem.X86_64.NttR.Model`, which this module and modules that import it used -/

section

/-! ### `MlKem.X86_64.NttLazy`, which this module and modules that import it used -/

section

/-! ### `MlKem.X86_64.Lazy`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: words congruent to coefficients

A word within a multiple of `q` and congruent to a coefficient (`Rep`), and
what a Montgomery product with a zeta (`mont_rep`) and a conditional addition of
`q` (`cadd_rep`) make of it.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG.Spec.MlKem
open W (montW caddW)

/-- The word of the zeta `ζ`, `ζ · 2¹⁶ mod q`, as the table of zetas holds it. -/
def zw (ζ : Zq) : BitVec 16 := BitVec.ofNat 16 (ζ.val * 65536 % 3329)

/-! ## Words congruent to coefficients -/

/-- The word `w` is congruent to `v` modulo `q`, and less than `b · q` in
magnitude. -/
def Rep (b : Nat) (w : BitVec 16) (v : Zq) : Prop :=
  -((b : Int) * 3329) < w.toInt ∧ w.toInt < (b : Int) * 3329 ∧ (w.toInt - (v.val : Int)) % 3329 = 0

/-- A canonical word represents its value. -/
theorem Rep.of_can {w : BitVec 16} {v : Zq} (h : w.toNat = v.val) : Rep 1 w v := by
  have hv := val_lt v
  have hi := W.toInt_of_lt (a := w) (by rw [h]; exact hv)
  rw [h] at hi
  refine ⟨by rw [hi]; omega_arith, by rw [hi]; omega_arith, by rw [hi, Int.sub_self]; rfl⟩

theorem zw_toNat (ζ : Zq) : (zw ζ).toNat = ζ.val * 65536 % 3329 := by
  rw [zw, BitVec.toNat_ofNat]
  have : ζ.val * 65536 % 3329 < 3329 := Nat.mod_lt _ (by decide)
  omega_arith

theorem zw_toInt (ζ : Zq) : (zw ζ).toInt = (ζ.val : Int) * 65536 % 3329 := by
  rw [W.toInt_of_lt (by rw [zw_toNat]; exact Nat.mod_lt _ (by decide)), zw_toNat]
  omega_arith

/-- `montW d (zw ζ)` represents `ζ · y` for any word `d ≡ y (mod q)`. -/
theorem mont_rep {d : BitVec 16} {y : Zq} (ζ : Zq) (h : (d.toInt - (y.val : Int)) % 3329 = 0) :
    Rep 1 (montW d (zw ζ)) (ζ * y) := by
  have hz := zw_toInt ζ
  have hz1 : 0 ≤ (zw ζ).toInt := by rw [hz]; omega_arith
  have hz2 : (zw ζ).toInt < 3329 := by rw [hz]; omega_arith
  have hd := W.toInt16_bounds d
  have hn : (d.toInt * (zw ζ).toInt).natAbs ≤ 32768 * 3328 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega_arith) (by omega_arith)
  have h1 := Int.le_natAbs (a := d.toInt * (zw ζ).toInt)
  have h2 := Int.le_natAbs (a := -(d.toInt * (zw ζ).toInt))
  rw [Int.natAbs_neg] at h2
  obtain ⟨m1, m2, m3⟩ := W.montW_spec (d := d) (z := zw ζ) (by omega_arith) (by omega_arith)
  have hm := W.mul_zm (ζ := (ζ.val : Int)) h hz
  have hc := W.cancel_R m3 hm
  have e1 : ((ζ * y).val : Int) = ((y.val : Int) * ζ.val) % 3329 := by
    rw [val_mul, Nat.mul_comm, Int.natCast_emod, Int.natCast_mul]; rfl
  refine ⟨by omega_using [m1], by omega_using [m2], ?_⟩
  rw [e1]
  generalize (montW d (zw ζ)).toInt = M at hc ⊢
  generalize (y.val : Int) * (ζ.val : Int) = P at hc ⊢
  omega_using [hc]

/-- A word in `(-q, q)` congruent to `v`, made canonical by `caddW`. -/
theorem cadd_rep {d : BitVec 16} {v : Zq} (h : Rep 1 d v) : (caddW d).toNat = v.val := by
  obtain ⟨h1, h2, h3⟩ := h
  have c := W.caddW_spec (d := d) (by omega_using [h1]) (by omega_using [h2])
  have hv := val_lt v
  have n := W.toNat_of_toInt (a := caddW d) (by rw [c]; exact Int.emod_nonneg _ (by decide))
  rw [c] at n
  omega_using [n, h3, hv]

end VG.Proof.MlKem.X86_64

end

end

end

/-!
# ML-KEM on x86-64: the low half of a signed product
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.NttR

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Proof.MlKem.X86_64 (zw cadd_rep)
open VG.Proof.MlKem (wBlockN wBlk_ok layF_get nttBlk_ok)

theorem setWidth_signExtend16 (a : BitVec 16) : (a.signExtend 32).setWidth 16 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have := a.isLt
  split <;> omega_using []

theorem lo_mul (a b : BitVec 16) : (mulWordsSigned a b).extractLsb' 0 16 = a * b := by
  rw [mulWordsSigned, ← BitVec.setWidth_eq_extractLsb' (by decide), BitVec.setWidth_mul _ _ (by decide),
    setWidth_signExtend16, setWidth_signExtend16]

end VG.Proof.MlKem.X86_64.NttR

end

end
