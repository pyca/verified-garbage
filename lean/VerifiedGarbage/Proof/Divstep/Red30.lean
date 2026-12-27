module
public import Mathlib.Data.Int.ModEq
public import VerifiedGarbage.Proof.Divstep.Alg32Def
public import VerifiedGarbage.Proof.Divstep.Red30Def

import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Divstep.Alg32
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import VerifiedGarbage.Proof.Divstep.Tc32Shr
import Mathlib.Algebra.Order.Ring.Abs
import VerifiedGarbage.Proof.Framework.Omega

/-! # Batches of 30 divsteps with the coefficients reduced by `2^30`

`invRun`'s `(d, f, g)` with coefficients `(a, b)` that each batch replaces by `(u a + v b, q a + r b)`
divided by `2^30` modulo `p` (rather than `invRun`'s `2^32`, `mred`), so that no scale is left at
the end: with `f ≡ x a` and `g ≡ x b` modulo `p` before a batch, they hold after it
(`batch_cong30`). -/

@[expose] public section

namespace VG.Proof.Divstep.W32

/-- A batch of 30 divsteps keeps `f ≡ x a`, `g ≡ x b` modulo `p` for coefficients `a', b'` with
`2^30 a' ≡ u a + v b` and `2^30 b' ≡ q a + r b`. -/
theorem batch_cong30 {p m x a b a' b' : Int} {s : IState} (hp : p % 2 = 1) (hp0 : 0 < p) (hf : s.f % 2 = 1)
    (hF : s.f ≡ x * a [ZMOD p]) (hG : s.g ≡ x * b [ZMOD p])
    (ha : 2 ^ 30 * a' ≡ (msteps 30 (MSt.init s.d s.f s.g)).u * a + (msteps 30 (MSt.init s.d s.f s.g)).v * b
      [ZMOD p])
    (hb : 2 ^ 30 * b' ≡ (msteps 30 (MSt.init s.d s.f s.g)).q * a + (msteps 30 (MSt.init s.d s.f s.g)).r * b
      [ZMOD p]) :
    (batch 30 p m s).f ≡ x * a' [ZMOD p] ∧ (batch 30 p m s).g ≡ x * b' [ZMOD p] := by
  obtain ⟨h1, h2⟩ := msteps_mat (d := s.d) (g := s.g) hf 30
  set t := msteps 30 (MSt.init s.d s.f s.g)
  have hpos : (0 : Int) < 2 ^ 30 := by norm_num
  have ef : 2 ^ 30 * ((t.u * s.f + t.v * s.g) / 2 ^ 30) = t.u * s.f + t.v * s.g := by
    rw [← h1, Int.mul_ediv_cancel_left _ hpos.ne']
  have eg : 2 ^ 30 * ((t.q * s.f + t.r * s.g) / 2 ^ 30) = t.q * s.f + t.r * s.g := by
    rw [← h2, Int.mul_ediv_cancel_left _ hpos.ne']
  refine ⟨cancel_pow2 (N := 30) hp hp0 ?_, cancel_pow2 (N := 30) hp hp0 ?_⟩
  · show 2 ^ 30 * ((t.u * s.f + t.v * s.g) / 2 ^ 30) ≡ _ [ZMOD p]
    rw [ef]
    calc t.u * s.f + t.v * s.g ≡ t.u * (x * a) + t.v * (x * b) [ZMOD p] := (hF.mul_left _).add (hG.mul_left _)
      _ = x * (t.u * a + t.v * b) := by ring
      _ ≡ x * (2 ^ 30 * a') [ZMOD p] := ha.symm.mul_left _
      _ = 2 ^ 30 * (x * a') := by ring
  · show 2 ^ 30 * ((t.q * s.f + t.r * s.g) / 2 ^ 30) ≡ _ [ZMOD p]
    rw [eg]
    calc t.q * s.f + t.r * s.g ≡ t.q * (x * a) + t.r * (x * b) [ZMOD p] := (hF.mul_left _).add (hG.mul_left _)
      _ = x * (t.q * a + t.r * b) := by ring
      _ ≡ x * (2 ^ 30 * b') [ZMOD p] := hb.symm.mul_left _
      _ = 2 ^ 30 * (x * b') := by ring

/-! ## The end -/

/-- `f` from its words modulo `M = 2^32 P`, `|f| < P`: its sign is the top half of `M`, and its
magnitude the low part of its words or of their negation. -/
theorem abs_words {P F T : Nat} {f : Int} (hP : 0 < P) (hF : F < 2 ^ 32 * P)
    (hFf : (F : Int) % ((2 ^ 32 * P : Nat) : Int) = f % ((2 ^ 32 * P : Nat) : Int)) (hf : f.natAbs < P) :
    (2 ^ 31 * P ≤ F ↔ f < 0) ∧ (¬ f < 0 → F % P = f.natAbs) ∧
      (f < 0 → ∀ b, T + F = 0 + 2 ^ 32 * P * b → T < 2 ^ 32 * P → T % P = f.natAbs) := by
  have hM : (0 : Int) < ((2 ^ 32 * P : Nat) : Int) := by exact_mod_cast Nat.mul_pos (by decide) hP
  have h2 : 2 * P ≤ 2 ^ 31 * P := Nat.mul_le_mul_right _ (by decide)
  have hPM : (2 ^ 32 * P : Nat) = 2 * (2 ^ 31 * P) := by rw [← Nat.mul_assoc]; rfl
  by_cases hneg : f < 0
  · have eF : (F : Int) = f + ((2 ^ 32 * P : Nat) : Int) := by
      have := Int.emod_emod_of_dvd f (dvd_refl ((2 ^ 32 * P : Nat) : Int))
      have e1 : (F : Int) % ((2 ^ 32 * P : Nat) : Int) = F := Int.emod_eq_of_lt (by omega_using []) (by exact_mod_cast hF)
      have e2 : f % ((2 ^ 32 * P : Nat) : Int) = f + ((2 ^ 32 * P : Nat) : Int) := by
        rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega_using [hf]) (by omega_using [hneg])]
      rw [← e1, hFf, e2]
    refine ⟨⟨fun _ => hneg, fun _ => by omega_using [hf, eF]⟩, fun h => absurd hneg h, fun _ b hb hT => ?_⟩
    have hb1 : b = 1 := by
      rcases Nat.lt_or_ge b 2 with h | h
      · rcases (by omega_using [h] : b = 0 ∨ b = 1) with rfl | rfl
        · omega_arith
        · rfl
      · have : 2 ^ 32 * P * 2 ≤ 2 ^ 32 * P * b := Nat.mul_le_mul_left _ h
        omega_using [hF, hb, hT, this]
    subst hb1
    have : (T : Int) = -f := by omega_using [eF, hb]
    rw [Nat.mod_eq_of_lt (by omega_using [hf, eF, hb])]; omega_using [eF, hb]
  · have eF : (F : Int) = f := by
      have e1 : (F : Int) % ((2 ^ 32 * P : Nat) : Int) = F := Int.emod_eq_of_lt (by omega_using []) (by exact_mod_cast hF)
      rw [← e1, hFf, Int.emod_eq_of_lt (by omega_using [hneg]) (by omega_using [hf])]
    refine ⟨⟨fun h => by omega_using [hf, eF, h], fun h => absurd h hneg⟩, fun _ => ?_, fun h => absurd h hneg⟩
    rw [Nat.mod_eq_of_lt (by omega_using [hf, eF])]; omega_using [eF]

/-! ## The coefficients as functions of the inputs

`red30 p t` is `t / 2^30` modulo the odd `p`, as `t ((p + 1) / 2)^30 mod p`: the unique
`D < p` with `2^30 D ≡ t`. `deRun p x i` is the pair `(d, e)` after `i` batches
from `(0, 1)`, so a run's coefficients are a function of `p` and `x` alone. -/

theorem red30_spec {p : Nat} (hp : p % 2 = 1) (t : Int) :
    red30 p t < p ∧ (2 ^ 30 * red30 p t : Int) ≡ t [ZMOD p] := by
  have hp0 : (0 : Int) < p := Int.natCast_pos.mpr (by omega_using [hp])
  have nn := Int.emod_nonneg (t * (((p + 1) / 2 : Nat) : Int) ^ 30) hp0.ne'
  have lt := Int.emod_lt_of_pos (t * (((p + 1) / 2 : Nat) : Int) ^ 30) hp0
  have e : ((red30 p t : Nat) : Int) = t * (((p + 1) / 2 : Nat) : Int) ^ 30 % p := by
    unfold red30; exact Int.toNat_of_nonneg nn
  refine ⟨by omega_using [lt, e], ?_⟩
  rw [e]
  have h2 : (2 : Int) * (((p + 1) / 2 : Nat) : Int) = p + 1 := by
    have : 2 * ((p + 1) / 2) = p + 1 := by omega_using [hp]
    exact_mod_cast this
  have one : ((p : Int) + 1) ^ 30 ≡ 1 [ZMOD p] := by
    have : (p : Int) + 1 ≡ 1 [ZMOD p] := by simp [Int.ModEq]
    simpa using this.pow 30
  calc 2 ^ 30 * (t * (((p + 1) / 2 : Nat) : Int) ^ 30 % p)
      ≡ 2 ^ 30 * (t * (((p + 1) / 2 : Nat) : Int) ^ 30) [ZMOD p] := (Int.mod_modEq _ _).mul_left _
    _ = t * ((p : Int) + 1) ^ 30 := by rw [← h2, mul_pow]; ring
    _ ≡ t * 1 [ZMOD p] := one.mul_left _
    _ = t := mul_one t

/-- `d`, `f` and `g` do not depend on `invRun`'s `m`. -/
theorem invRun_dfg_m {p m m' x : Int} (hp : p % 2 = 1) (i : Nat) :
    (invRun 30 p m x i).d = (invRun 30 p m' x i).d ∧ (invRun 30 p m x i).f = (invRun 30 p m' x i).f ∧
      (invRun 30 p m x i).g = (invRun 30 p m' x i).g := by
  have h := (invRun_dfg (N := 30) (m := m) (x := x) hp i).1
  have h' := (invRun_dfg (N := 30) (m := m') (x := x) hp i).1
  rw [← h'] at h
  simp only [Prod.mk.injEq] at h
  exact h

/-- With `f ≡ x d` and `g ≡ x e` modulo `p` throughout. -/
theorem deRun_cong {p x : Nat} (hp : p % 2 = 1) (hp1 : 1 < p) : ∀ i,
    (invRun 30 p 0 x i).f ≡ x * (deRun p x i).1 [ZMOD p] ∧
      (invRun 30 p 0 x i).g ≡ x * (deRun p x i).2 [ZMOD p] ∧ (deRun p x i).1 < p ∧ (deRun p x i).2 < p
  | 0 => by
    refine ⟨?_, ?_, by simp only [deRun]; omega_using [hp], by simp only [deRun]; exact hp1⟩
    · simp [invRun, deRun, Int.ModEq]
    · simp [invRun, deRun]
  | i + 1 => by
    obtain ⟨hF, hG, -, -⟩ := deRun_cong hp hp1 i
    have hpI : (p : Int) % 2 = 1 := by exact_mod_cast hp
    have hodd := (invRun_dfg (N := 30) (m := 0) (x := (x : Int)) hpI i).2
    obtain ⟨a1, a2⟩ := red30_spec hp ((msteps 30 (MSt.init (invRun 30 p 0 x i).d (invRun 30 p 0 x i).f
      (invRun 30 p 0 x i).g)).u * (deRun p x i).1 + (msteps 30 (MSt.init (invRun 30 p 0 x i).d
      (invRun 30 p 0 x i).f (invRun 30 p 0 x i).g)).v * (deRun p x i).2)
    obtain ⟨b1, b2⟩ := red30_spec hp ((msteps 30 (MSt.init (invRun 30 p 0 x i).d (invRun 30 p 0 x i).f
      (invRun 30 p 0 x i).g)).q * (deRun p x i).1 + (msteps 30 (MSt.init (invRun 30 p 0 x i).d
      (invRun 30 p 0 x i).f (invRun 30 p 0 x i).g)).r * (deRun p x i).2)
    have c := batch_cong30 (m := 0) hpI (by omega_using [hp]) hodd hF hG a2 b2
    simp only [invRun, deRun, deStep]
    exact ⟨c.1, c.2, a1, b1⟩

end VG.Proof.Divstep.W32
