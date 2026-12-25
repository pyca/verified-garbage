module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Finish
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.StartOk
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass

/-!
# The P-384 IFMA inversion on x86-64: the whole code

The integer facts of the finish (the sign of `f`, the reduction by `2^19`, the result below `m`),
and the code from the start through the passes to the finish.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-! ## Integer facts of the finish -/

/-- The sign of `f = ±1` is bit 1 of its low limb. -/
theorem rep_bit {l : Nat → BitVec 64} {f : Int} (h : Rep l f) (hf : f = 1 ∨ f = -1) :
    ((l 0).toNat / 2 % 2 = 1 ↔ f = -1) := by
  obtain ⟨hl, hv⟩ := h
  have e : V l = ((l 0).toNat : Int) + 2 ^ 52 * (((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) +
      2 ^ 52 * (((l 3).toNat : Int) + 2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) +
      2 ^ 52 * (((l 6).toNat : Int) + 2 ^ 52 * ((l 7).toNat : Int))))))) - (2 ^ 52) ^ 7 * 2 ^ 51 := by
    simp only [V, LIn.val8]
  have h0 := hl 0 (by decide)
  rw [hv] at e
  generalize ((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) + 2 ^ 52 * (((l 3).toNat : Int) +
      2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) + 2 ^ 52 * (((l 6).toNat : Int) +
      2 ^ 52 * ((l 7).toNat : Int)))))) = K at e
  omega

/-- The reduction by `2^19` divides exactly: `q = m' W mod 2^19` with `m' m ≡ -1 (mod 2^52)`. -/
theorem div19 {W M w0 m0 minv : Nat} (hW : W % 2 ^ 64 = w0) (hM : M % 2 ^ 64 = m0)
    (hmi : minv * m0 % 2 ^ 52 = 2 ^ 52 - 1) : (W + minv * w0 % 2 ^ 19 * M) % 2 ^ 19 = 0 := by
  have eW := Nat.mod_add_div W (2 ^ 64)
  have eM := Nat.mod_add_div M (2 ^ 64)
  have eq := Nat.mod_add_div (minv * w0) (2 ^ 19)
  have ek := Nat.mod_add_div (minv * m0) (2 ^ 52)
  rw [hW] at eW
  rw [hM] at eM
  rw [hmi] at ek
  generalize W / 2 ^ 64 = A at eW
  generalize M / 2 ^ 64 = B at eM
  generalize minv * w0 / 2 ^ 19 = C at eq
  generalize minv * m0 / 2 ^ 52 = K at ek
  generalize minv * w0 % 2 ^ 19 = Q at eq ⊢
  have key : ((W + Q * M : Nat) : Int) = 2 ^ 19 * ((w0 : Int) * 2 ^ 33 * (K + 1) + 2 ^ 45 * A + Q * 2 ^ 45 * B -
      (C : Int) * m0) := by
    have eW' : (W : Int) = w0 + 2 ^ 64 * A := by exact_mod_cast eW.symm
    have eM' : (M : Int) = m0 + 2 ^ 64 * B := by exact_mod_cast eM.symm
    have eq' : (Q : Int) + 2 ^ 19 * C = (minv : Int) * w0 := by exact_mod_cast eq
    have ek' : ((2 ^ 52 - 1 : Nat) : Int) + 2 ^ 52 * K = (minv : Int) * m0 := by exact_mod_cast ek
    rw [show ((2 ^ 52 - 1 : Nat) : Int) = 2 ^ 52 - 1 by norm_num] at ek'
    push_cast
    linear_combination eW' + (Q : Int) * eM' + (m0 : Int) * eq' - (w0 : Int) * ek'
  omega

/-- The finish's value: `W = ±D + 32 m` (modulo `2^448`), its reduction `R = (W + q m) / 2^19` below `2 m`, and
`R mod m` is `±D / 2^19` modulo `m`, `0` when `m ∣ D`. -/
theorem fin_int {M : Nat} {D : Int} (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6) (hD : |D| < 31 * M)
    (b : Bool) {W : Nat} (hWl : W < (2 ^ 64) ^ 7)
    (hW : (W : Int) % (2 ^ 64) ^ 7 = ((if b then -D else D) + 32 * M) % (2 ^ 64) ^ 7) {q : Nat} (hq : q < 2 ^ 19)
    (hdiv : (W + q * M) % 2 ^ 19 = 0) :
    (W + q * M) / 2 ^ 19 < 2 * M ∧
      (M : Int) ∣ (((W + q * M) / 2 ^ 19 % M : Nat) : Int) * 2 ^ 19 - (if b then -D else D) ∧
      ((M : Int) ∣ D → (W + q * M) / 2 ^ 19 % M = 0) := by
  generalize hS : (if b then -D else D) = S at hW ⊢
  have hSD : |S| = |D| := by rw [← hS]; split <;> simp
  have hS1 := (abs_lt.mp (hSD ▸ hD : |S| < 31 * (M : Int)))
  have hF : (W : Int) = S + 32 * M := by
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hWl), Int.emod_eq_of_lt (by omega) (by
      have : (M : Int) < (2 ^ 64) ^ 6 := by exact_mod_cast hM
      have : (0 : Int) < (2 ^ 64) ^ 6 := by positivity
      nlinarith)] at hW
    exact hW
  have hR := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  generalize (W + q * M) / 2 ^ 19 = R at hR ⊢
  have hqM : q * M ≤ (2 ^ 19 - 1) * M := Nat.mul_le_mul_right _ (by omega)
  have hRi : (R : Int) * 2 ^ 19 = S + 32 * M + q * M := by
    rw [← hF]; exact_mod_cast hR
  refine ⟨?_, ?_, fun hd => ?_⟩
  · have : W < 63 * M := by omega
    omega
  · have e := Nat.mod_add_div R M
    have e' : ((R % M : Nat) : Int) = R - M * (R / M : Nat) := by
      have : ((R % M : Nat) : Int) + M * (R / M : Nat) = R := by exact_mod_cast e
      linarith
    rw [e']
    exact ⟨32 + q - (R / M : Nat) * 2 ^ 19, by linear_combination hRi⟩
  · have hdS : (M : Int) ∣ S := by
      rw [← hS]; split
      · exact (Int.dvd_neg).mpr hd
      · exact hd
    have h2 : (M : Int) ∣ 2 ^ 19 * R := by
      rw [mul_comm, hRi]
      exact Int.dvd_add (Int.dvd_add hdS (Dvd.intro_left _ rfl)) (Dvd.intro_left _ rfl)
    have h3 := VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul (by exact_mod_cast hMo) 19 h2
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h3)

end VG.Proof.Weierstrass.X86_64.Inv52
