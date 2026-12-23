module

public import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM: the coefficients whole vectors of candidates add

The candidates less than `q` of `m` chunks of SHAKE128 output (`accN`), in
order. `m` iterations of `SampleNTT`'s loop append them, up to 256
coefficients (`sampleAfter_take`): the vector samplers store them all, and
cut the list off at the end.
-/

@[expose] public section

namespace VG.Proof.MlKem

open VG.Spec.MlKem

/-- Candidate `k < 8` of the four chunks of `out` from byte `p`: `d₁` (`k`
even) or `d₂` (`k` odd) of chunk `k / 2`. -/
def cand4 (out : Nat → Byte) (p k : Nat) : Nat :=
  if k % 2 = 0 then (out (p + 3 * (k / 2))).toNat + 256 * ((out (p + 3 * (k / 2) + 1)).toNat % 16)
  else (out (p + 3 * (k / 2) + 1)).toNat / 16 + 16 * (out (p + 3 * (k / 2) + 2)).toNat

/-- The coefficients a chunk adds, if there is room for two. -/
def pair (c₀ c₁ c₂ : Byte) : List Zq :=
  (if c₀.toNat + 256 * (c₁.toNat % 16) < q then [ofNat (c₀.toNat + 256 * (c₁.toNat % 16))] else []) ++
    (if c₁.toNat / 16 + 16 * c₂.toNat < q then [ofNat (c₁.toNat / 16 + 16 * c₂.toNat)] else [])

theorem pair_length (c₀ c₁ c₂ : Byte) : (pair c₀ c₁ c₂).length ≤ 2 := by
  unfold pair; split <;> split <;> simp

theorem sampleStepCap_room {a : List Zq} (h : a.length + 2 ≤ n) (c₀ c₁ c₂ : Byte) :
    sampleStepCap a c₀ c₁ c₂ = a ++ pair c₀ c₁ c₂ := by
  unfold sampleStepCap sampleStep pair
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega_arith))]
  dsimp only
  split <;> split <;> simp_all <;> omega_arith

theorem fm2 {α : Type} (p : Nat → Bool) (f : Nat → α) (k : Nat) :
    ([k, k + 1].filter p).map f = (if p k then [f k] else []) ++ (if p (k + 1) then [f (k + 1)] else []) := by
  simp only [List.filter_cons, List.filter_nil]
  cases p k <;> cases p (k + 1) <;> rfl

/-- The candidates less than `q` of the `m` chunks from byte `p`, as coefficients. -/
def accN (out : Nat → Byte) (p m : Nat) : List Zq :=
  ((List.range (2 * m)).filter fun k => decide (cand4 out p k < q)).map fun k => ofNat (cand4 out p k)

theorem accN_succ (out : Nat → Byte) (p m : Nat) :
    accN out p (m + 1) = accN out p m ++ pair (out (p + 3 * m)) (out (p + 3 * m + 1)) (out (p + 3 * m + 2)) := by
  rw [accN, show 2 * (m + 1) = 2 * m + 1 + 1 by omega_arith, List.range_succ, List.range_succ, List.append_assoc,
    List.filter_append, List.map_append, List.singleton_append, fm2]
  simp only [cand4, pair, show 2 * m % 2 = 0 by omega_arith, show ¬ (2 * m + 1) % 2 = 0 by omega_arith,
    show 2 * m / 2 = m by omega_arith, show (2 * m + 1) / 2 = m by omega_arith, ite_true, ite_false, decide_eq_true_eq]
  rfl

/-- An iteration adds the candidates less than `q` of its chunk, up to 256 coefficients. -/
theorem sampleStepCap_take {a : List Zq} (h : a.length ≤ n) (c₀ c₁ c₂ : Byte) :
    sampleStepCap a c₀ c₁ c₂ = (a ++ pair c₀ c₁ c₂).take n := by
  by_cases h2 : a.length + 2 ≤ n
  · have := pair_length c₀ c₁ c₂
    rw [sampleStepCap_room h2, List.take_of_length_le (by rw [List.length_append]; omega_arith)]
  · by_cases h1 : a.length = n
    · rw [sampleStepCap_full h1, ← h1, List.take_left]
    · have e : n = a.length + 1 := by omega_arith
      unfold sampleStepCap sampleStep pair
      rw [ite_eq_right h1, e, List.take_length_add_append]
      dsimp only
      split <;> split <;> simp_all

/-- `u` iterations add the candidates less than `q` of their chunks, up to 256 coefficients. -/
theorem sampleAfter_take {a : List Zq} (ha : a.length ≤ n) (out : Nat → Byte) (t : Nat) :
    ∀ u, sampleAfter a out (t + u) = (sampleAfter a out t ++ accN out (3 * t) u).take n
  | 0 => by
    rw [Nat.add_zero, show accN out (3 * t) 0 = [] from rfl, List.append_nil,
      List.take_of_length_le (sampleAfter_length_le ha out t)]
  | u + 1 => by
    have hl := sampleAfter_length_le ha out (t + u)
    rw [← Nat.add_assoc, sampleAfter_succ, sampleStepCap_take hl, sampleAfter_take ha out t u, accN_succ,
      ← List.append_assoc, show 3 * (t + u) = 3 * t + 3 * u by omega_arith]
    generalize sampleAfter a out t ++ accN out (3 * t) u = X
    generalize pair _ _ _ = P
    by_cases hX : X.length ≤ n
    · rw [List.take_of_length_le hX]
    · rw [List.take_append_of_le_length (by rw [List.length_take]; omega_arith), List.take_take, Nat.min_self,
        List.take_append_of_le_length (by omega_arith)]

/-- `t` chunks, then `k` more. -/
theorem sampleAfter_add (L : List Zq) (B : Nat → Byte) (t k : Nat) :
    sampleAfter (sampleAfter L B t) (fun i => B (3*t+i)) k=sampleAfter L B (t+k) := by
  induction k with
  | zero => simp only [sampleAfter_zero,Nat.add_zero]
  | succ k ih =>
    rw [sampleAfter_succ,ih,show t+(k+1)=(t+k)+1 by omega_using [],sampleAfter_succ]
    congr 1 <;> congr 1 <;> omega_using []

theorem accN_add (out : Nat → Byte) (p m : Nat) :
    ∀ k, accN out p (m + k) = accN out p m ++ accN out (p + 3 * m) k
  | 0 => by rw [Nat.add_zero, show accN out (p + 3 * m) 0 = [] from rfl, List.append_nil]
  | k + 1 => by
    rw [← Nat.add_assoc, accN_succ, accN_add out p m k, accN_succ, List.append_assoc,
      show p + 3 * (m + k) = p + 3 * m + 3 * k by omega_arith]

theorem accN_length (out : Nat → Byte) (p m : Nat) : (accN out p m).length ≤ 2 * m := by
  unfold accN
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])

end VG.Proof.MlKem
