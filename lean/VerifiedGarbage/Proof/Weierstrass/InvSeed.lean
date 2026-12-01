module

public import VerifiedGarbage.Proof.Divstep.TcS
public import VerifiedGarbage.Proof.Divstep.Bound
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion by divsteps from a seed

What the inversions that several moduli share, on x86-64 and on AArch64, compute
(`seedRun_toM`): the result up to the sign of `f`, from a run with `b = c` (`invRunC`).
-/

@[expose] public section

namespace VG.Proof.Divstep

/-! ## A run from `b = c`

A shared inversion starts `b` at a seed `c` rather than `1`, so that `a` ends
scaled by `c`: `invRunC` is `invRunS` from `b = c`, whose `d`, `f`, `g` are
`invRun`'s and whose `a`, `b` are `c` times its, modulo `p` (`invRunC_rel`). -/

/-- `invRunS` from `(d, f, g, a, b) = (1, p, x, 0, c)`. -/
def invRunC (N : Nat) (p m x c : Int) : Nat → IState
  | 0 => ⟨1, p, x, 0, c⟩
  | B + 1 => batchS N p m (invRunC N p m x c B)

theorem invRunC_one (N : Nat) (p m x : Int) : ∀ B, invRunC N p m x 1 B = invRunS N p m x B
  | 0 => rfl
  | B + 1 => by simp only [invRunC, invRunS, invRunC_one N p m x B]

/-- `mredRaw` of `c t` is `c` times `mred t`, modulo `p`. -/
theorem mredRaw_mul_cong {p m t c : Int} (hp : p % 2 = 1) (hp0 : 0 < p) (hm : (p * m + 1) % 2 ^ 64 = 0) :
    mredRaw p m (c * t) ≡ c * mred p m t [ZMOD p] := by
  apply cancel_pow2 (N := 64) hp hp0
  have e : 2 ^ 64 * mredRaw p m (c * t) ≡ c * t [ZMOD p] := by
    rw [mredRaw_spec hm]; exact Int.add_mul_emod_self_right _ _ _
  refine e.trans ?_
  have h := (mred_cong (t := t) hm).symm.mul_left c
  rw [show c * (2 ^ 64 * mred p m t) = 2 ^ 64 * (c * mred p m t) by ring] at h
  exact h

theorem invRunC_rel {N : Nat} {p m x c : Int} (hp : p % 2 = 1) (hp0 : 0 < p) (hm : (p * m + 1) % 2 ^ 64 = 0) :
    ∀ B, (invRunC N p m x c B).d = (invRun N p m x B).d ∧ (invRunC N p m x c B).f = (invRun N p m x B).f ∧
      (invRunC N p m x c B).g = (invRun N p m x B).g ∧
      (invRunC N p m x c B).a ≡ c * (invRun N p m x B).a [ZMOD p] ∧
      (invRunC N p m x c B).b ≡ c * (invRun N p m x B).b [ZMOD p]
  | 0 => ⟨rfl, rfl, rfl, by simp [invRunC, invRun, Int.ModEq], by simp [invRunC, invRun, Int.ModEq]⟩
  | B + 1 => by
    obtain ⟨hd, hf, hg, ha, hb⟩ := invRunC_rel (N := N) (x := x) (c := c) hp hp0 hm B
    simp only [invRunC, invRun, batchS, batch]
    rw [hd, hf, hg]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · refine (mredRaw_cong hp hp0 hm (((ha.mul_left _).add (hb.mul_left _)).trans ?_)).trans
        (mredRaw_mul_cong hp hp0 hm)
      rw [show ∀ u v a b : Int, u * (c * a) + v * (c * b) = c * (u * a + v * b) from fun _ _ _ _ => by ring]
    · refine (mredRaw_cong hp hp0 hm (((ha.mul_left _).add (hb.mul_left _)).trans ?_)).trans
        (mredRaw_mul_cong hp hp0 hm)
      rw [show ∀ u v a b : Int, u * (c * a) + v * (c * b) = c * (u * a + v * b) from fun _ _ _ _ => by ring]

/-- `a`, `b` stay in `(-p, 2p)`, from `c` in it. -/
theorem invRunC_range {N : Nat} (hN : N ≤ 62) {p m x c : Int} (hp1 : 1 < p) (hm : (p * m + 1) % 2 ^ 64 = 0)
    (hc0 : -p < c) (hc1 : c < 2 * p) :
    ∀ B, -p < (invRunC N p m x c B).a ∧ (invRunC N p m x c B).a < 2 * p ∧
      -p < (invRunC N p m x c B).b ∧ (invRunC N p m x c B).b < 2 * p
  | 0 => by simp only [invRunC]; omega_arith
  | B + 1 => by
    obtain ⟨a0, a1, b0, b1⟩ := invRunC_range (x := x) hN hp1 hm hc0 hc1 B
    set s := invRunC N p m x c B
    obtain ⟨bu, bq⟩ := msteps_bnd s.d s.f s.g N
    have ha : |s.a| ≤ 2 * p := abs_le.mpr ⟨by omega_arith, by omega_arith⟩
    have hb : |s.b| ≤ 2 * p := abs_le.mpr ⟨by omega_arith, by omega_arith⟩
    have rA := mredRaw_range (by omega_arith) hm (comb_le2 hN (by omega_arith) bu ha hb)
    have rB := mredRaw_range (by omega_arith) hm (comb_le2 hN (by omega_arith) bq ha hb)
    simp only [invRunC, batchS]
    exact ⟨rA.1, rA.2, rB.1, rB.2⟩

/-- Divsteps from `g = 0` keep `f`. -/
theorem divsteps_g0 : ∀ (k : Nat) (d f : Int), (divsteps k (d, f, 0)).2.1 = f
  | 0, _, _ => rfl
  | k + 1, d, f => by
    rw [divsteps, show divstep (d, f, 0) = (2 + d, f, 0) by simp [divstep]]
    exact divsteps_g0 k _ _

/-- The inversion of `0` ends with `f = p`. -/
theorem invRun_f_zero {N : Nat} {p m : Int} (hp : p % 2 = 1) (B : Nat) : (invRun N p m 0 B).f = p := by
  obtain h := (invRun_dfg (N := N) (m := m) (x := 0) hp B).1
  obtain e : (invRun N p m 0 B).f = (divsteps (N * B) (1, p, 0)).2.1 := by rw [← h]
  rw [e, divsteps_g0]

end VG.Proof.Divstep

namespace VG.Proof.Weierstrass

/-- A signed number of `n + 1` words, of magnitude below `2^(64 n)`, is negative iff its top word's top bit is set. -/
theorem top_sign {W n : Nat} {f : Int} (hW : W < 2 ^ (64 * (n + 1)))
    (hf : (W : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) = f % ((2 ^ (64 * (n + 1)) : Nat) : Int))
    (hf0 : -((2 ^ (64 * n) : Nat) : Int) < f) (hf1 : f < ((2 ^ (64 * n) : Nat) : Int)) :
    2 ^ (64 * n) * 2 ^ 63 ≤ W ↔ f < 0 := by
  rw [show 64 * (n + 1) = 64 * n + 64 by omega_using [], Nat.pow_add,
    show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at hW hf
  rw [show (2 : Nat) ^ 63 = 9223372036854775808 from rfl]
  generalize 2 ^ (64 * n) = Q at *
  obtain hQ : 0 < Q := by omega_using [hf0, hf1]
  rw [Int.emod_eq_of_lt (by omega_using []) (by push_cast; omega_using [hW])] at hf
  by_cases h : f < 0
  · rw [← Int.add_mul_emod_self_left f ((Q * 18446744073709551616 : Nat) : Int) 1,
      Int.emod_eq_of_lt (by push_cast; omega_using [h, hf0, hQ]) (by push_cast; omega_using [h])] at hf
    push_cast at hf
    simp only [h, iff_true]; omega_using [hf, hf0, hQ]
  · rw [Int.emod_eq_of_lt (by omega_using [h]) (by push_cast; omega_using [hf1, hQ])] at hf
    simp only [h, iff_false]; omega_using [hf, hf1, hQ]

/-- A run from the seed `c = 2^(5 B) R² mod m` ends with the inverse in Montgomery form: `a` in `[0, m)`,
or its negative by the sign of `f`. -/
theorem seedRun_toM {m n B mi X c A acc : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m) (hm2 : 2 < m)
    (hR : UnitMod m (2 ^ (64 * n))) (hmi : ((m : Int) * (mi : Int) + 1) % 2 ^ 64 = 0) (hmP : m < 2 ^ (64 * n))
    (hX : X < m) (hbound : (n ≤ 4 ∧ 590 ≤ 59 * B) ∨ (n ≤ 6 ∧ 885 ≤ 59 * B) ∨ (n ≤ 9 ∧ 1328 ≤ 59 * B))
    (hseed : c = 2 ^ (5 * B) * (2 ^ (64 * n)) ^ 2 % m)
    (hA : (A : Int) = Divstep.norm m (Divstep.invRunC 59 m mi X c B).a)
    (hacc : acc = if (Divstep.invRunC 59 m mi X c B).f < 0 then m - A else A) :
    acc < m ∧ toM m (2 ^ (64 * n)) acc = toM m (2 ^ (64 * n)) X ^ (m - 2) := by
  obtain hm2' : m % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega_using [hm2]) |> fun h => by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega_using [hk]⟩) (by omega_using [h])
    · omega_using [hk])
  obtain hcm : c < m := by rw [hseed]; exact Nat.mod_lt _ (by omega_using [hm2])
  obtain ⟨-, rf, -, ra, -⟩ := Divstep.invRunC_rel (N := 59) (x := (X : Int)) (c := (c : Int))
    (by exact_mod_cast hm2') (by omega_using [hm2]) hmi B
  obtain ⟨ra0, ra1, -, -⟩ := Divstep.invRunC_range (N := 59) (x := (X : Int)) (c := (c : Int)) (by decide)
    (by exact_mod_cast hpr.one_lt) hmi (by omega_using [hm2]) (by omega_using [hcm]) B
  obtain ⟨-, -, -, -, ba0, -, -, -⟩ := Divstep.invRun_bounds (N := 59) (by decide) (p := m)
    (m := mi) (x := X) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi
    (by omega_using []) (by exact_mod_cast hX) B
  -- The arithmetic.
  rw [rf] at hacc
  set I := Divstep.invRun 59 m mi X B with hId
  obtain ⟨A0, hA0⟩ : ∃ A0 : Nat, (A0 : Int) = I.a := ⟨I.a.toNat, Int.toNat_of_nonneg ba0⟩
  obtain hAc : (A : Int) ≡ c * A0 [ZMOD m] := by rw [hA, hA0]; exact Divstep.norm_cong.trans ra
  obtain hAm : A < m := by
    obtain ⟨-, h⟩ := Divstep.norm_range ra0 ra1
    rw [← hA] at h; exact_mod_cast h
  obtain hc : (c : Int) ≡ 2 ^ (5 * B) * (2 ^ (64 * n)) ^ 2 [ZMOD m] := by
    rw [hseed]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  obtain hm0 : (m : Int) ≡ 0 [ZMOD m] := Int.emod_self.trans (Int.zero_emod _).symm
  -- The divsteps end.
  obtain done : ∀ x : Int, 0 ≤ x → x < m → (Divstep.divsteps (59 * B) (1, m, x)).2.2 = 0 ∧
      (Divstep.divsteps (59 * B) (1, m, x)).2.1.natAbs = Int.gcd m x := fun x h0 h1 => by
    obtain hodd : (m : Int) % 2 = 1 := by exact_mod_cast hm2'
    obtain hfn : (m : Int) < 2 ^ (64 * n) := by exact_mod_cast hmP
    exact Divstep.divsteps_words hodd h0 h1.le hfn hbound
  obtain spec : X ≠ 0 → (I.f = 1 ∨ I.f = -1) ∧ (X : Int) * (I.f * A0) * 2 ^ (5 * B) ≡ 1 [ZMOD m] :=
    fun hX0 => by
      obtain h := Divstep.invRun_spec (N := 59) (B := B) (by decide) (by exact_mod_cast hm2')
        (by exact_mod_cast hpr.one_lt) hmi (done X (by omega_using []) (by exact_mod_cast hX)) (by
          rw [Int.gcd_natCast_natCast]
          exact hpr.coprime_of_lt (by omega_using [hX0]) hX)
      rw [show (64 - 59) * B = 5 * B by omega_using [], ← hA0] at h
      exact h
  -- The constant the result is multiplied by.
  set Cs : Nat := ((I.f * (2 ^ (5 * B) * (2 ^ (64 * n)) ^ 3)) % m).toNat with hCsd
  obtain hCs : (Cs : Int) ≡ I.f * (2 ^ (5 * B) * (2 ^ (64 * n)) ^ 3) [ZMOD m] := by
    rw [hCsd, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega_using [hm2]))]; exact Int.mod_modEq _ _
  -- `acc` and its congruence.
  obtain key : acc < m ∧
      acc * 2 ^ (64 * n) % m = A0 * Cs % m := by
    by_cases hX0 : X = 0
    · obtain hIa : I.a = 0 := by
        rw [hId, hX0, Nat.cast_zero]; exact (Divstep.invRun_zero (by omega_using [hm2]) B).2
      obtain hIf : I.f = m := by
        rw [hId, hX0, Nat.cast_zero]; exact Divstep.invRun_f_zero (by exact_mod_cast hm2') B
      obtain e0 : A0 = 0 := by omega_using [hA0, hIa]
      rw [e0, Nat.cast_zero, Int.mul_zero] at hAc
      obtain eA : A = 0 := by
        have hz : (A : Int) % m = 0 % m := hAc
        obtain hAm' : (A : Int) < m := by exact_mod_cast hAm
        rw [Int.zero_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) hAm'] at hz
        exact_mod_cast hz
      rw [hacc, hIf, eA, e0]
      simp only [show ¬ ((m : Int) < 0) by omega_using [], ↓reduceIte, Nat.zero_mul, Nat.zero_mod]
      exact ⟨by omega_using [hm2], by simp⟩
    · obtain ⟨hf, hsp⟩ := spec hX0
      -- `A ≠ 0`, else `m ∣ R²`.
      obtain hA0' : A ≠ 0 := fun h => by
        rw [h, Nat.cast_zero] at hAc
        obtain e : ((2 : Int) ^ (64 * n)) ^ 2 ≡ 0 [ZMOD m] :=
          calc ((2 : Int) ^ (64 * n)) ^ 2 = (2 ^ (64 * n)) ^ 2 * 1 := by ring
            _ ≡ (2 ^ (64 * n)) ^ 2 * ((X : Int) * (I.f * A0) * 2 ^ (5 * B)) [ZMOD m] :=
              hsp.symm.mul_left _
            _ = X * I.f * (2 ^ (5 * B) * (2 ^ (64 * n)) ^ 2 * A0) := by ring
            _ ≡ X * I.f * (c * A0) [ZMOD m] := ((hc.mul_right _).symm.mul_left _)
            _ ≡ X * I.f * 0 [ZMOD m] := hAc.symm.mul_left _
            _ = 0 := by ring
        obtain hd : ((m : Nat) : Int) ∣ (((2 ^ (64 * n)) ^ 2 : Nat) : Int) := by
          push_cast; exact (Int.modEq_zero_iff_dvd).mp e
        obtain hd2 := hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hd))
        obtain hle := Nat.le_of_dvd (by decide) hd2
        omega_using [hm2, hle]
      obtain base₁ : (A : Int) * 2 ^ (64 * n) ≡
          2 ^ (5 * B) * (2 ^ (64 * n)) ^ 3 * A0 [ZMOD m] :=
        calc (A : Int) * 2 ^ (64 * n) ≡ c * A0 * 2 ^ (64 * n) [ZMOD m] := hAc.mul_right _
          _ ≡ 2 ^ (5 * B) * (2 ^ (64 * n)) ^ 2 * A0 * 2 ^ (64 * n) [ZMOD m] :=
            (hc.mul_right _).mul_right _
          _ = 2 ^ (5 * B) * (2 ^ (64 * n)) ^ 3 * A0 := by ring
      rcases hf with hf | hf
      · rw [hacc, hf]
        simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte]
        refine ⟨hAm, ?_⟩
        obtain h : ((A * 2 ^ (64 * n) : Nat) : Int) ≡ ((A0 * Cs : Nat) : Int) [ZMOD m] := by
          push_cast
          refine base₁.trans ?_
          rw [hf] at hCs
          refine (Int.ModEq.trans ?_ (hCs.symm.mul_left _))
          rw [show (2 : Int) ^ (5 * B) * (2 ^ (64 * n)) ^ 3 * A0 =
            A0 * (1 * (2 ^ (5 * B) * (2 ^ (64 * n)) ^ 3)) by ring]
        exact Int.natCast_modEq_iff.mp h
      · rw [hacc, hf]
        simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte]
        refine ⟨by omega_using [hA0', hAm], ?_⟩
        obtain h : (((m - A) * 2 ^ (64 * n) : Nat) : Int) ≡ ((A0 * Cs : Nat) : Int) [ZMOD m] := by
          rw [Nat.cast_mul, Nat.cast_sub hAm.le]
          push_cast
          refine ((hm0.sub_right _).mul_right _).trans ?_
          rw [show ((0 : Int) - A) * 2 ^ (64 * n) = -((A : Int) * 2 ^ (64 * n)) by ring]
          refine base₁.neg.trans ?_
          rw [hf] at hCs
          refine (Int.ModEq.trans ?_ (hCs.symm.mul_left _))
          rw [show -((2 : Int) ^ (5 * B) * (2 ^ (64 * n)) ^ 3 * A0) =
            A0 * (-1 * (2 ^ (5 * B) * (2 ^ (64 * n)) ^ 3)) by ring]
        exact Int.natCast_modEq_iff.mp h
  refine ⟨key.1, hT (K := 2 ^ (5 * B)) (f := I.f) (a := A0) (Cs := Cs) hm2 hR hX ?_ ?_ ?_ key.2⟩
  · intro hX0
    obtain h := (Divstep.invRun_zero (N := 59) (p := m) (m := mi) (by omega_using [hX]) B).2
    obtain hIa : I.a = 0 := by rw [hId, hX0, Nat.cast_zero]; exact h
    omega_using [hA0, hIa]
  · intro hX0
    obtain h := (spec hX0).2
    push_cast
    exact h
  · intro _
    push_cast
    exact hCs

end VG.Proof.Weierstrass
