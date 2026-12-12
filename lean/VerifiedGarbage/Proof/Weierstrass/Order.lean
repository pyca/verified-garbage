module

public import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The order of `G`, by the kernel

`ladRep C P k nb i` is the ladder's representative of `[k >>> (nb - i)]P`
after `i` of the `nb` bits of `k` from the top, by the complete formulas
(`ladRep_rep`, from `Law.step`); for `k < 2^nb`, after all of them, of
`[k]P`. Its `Z` is zero exactly for `O`, so the kernel's evaluation of
`ladRep` for `k = n` gives `[n]G = O` (`mul_n_of_ladRep`): with `n` prime,
`G` has order `n`, which the comb's Jacobian additions need
(`Proof/Weierstrass/Booth.lean`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- The ladder's representative after `i` of the `nb` bits of `k`, from the
top: a doubling, then an addition of `P` kept for a set bit. -/
def ladRep (C : Curve) (Px Py Pz : Fe C) (k nb : Nat) : Nat → Fe C × Fe C × Fe C
  | 0 => (0, 1, 0)
  | i + 1 =>
    let r := ladRep C Px Py Pz k nb i
    let d := rcbAdd (Fin.ofNat C.p C.a) (Fin.ofNat C.p (3 * C.b)) r.1 r.2.1 r.2.2 r.1 r.2.1 r.2.2
    let t := rcbAdd (Fin.ofNat C.p C.a) (Fin.ofNat C.p (3 * C.b)) d.1 d.2.1 d.2.2 Px Py Pz
    if k.testBit (nb - (i + 1)) then t else d

theorem ladRep_rep (hC : Law C) {P : Point C} (hP : onCurve C P = true) {Px Py Pz : Fe C}
    (hPr : Rep C Px Py Pz P) {k nb : Nat} (hk : k < 2 ^ nb) :
    ∀ i ≤ nb, Rep C (ladRep C Px Py Pz k nb i).1 (ladRep C Px Py Pz k nb i).2.1
      (ladRep C Px Py Pz k nb i).2.2 (mul (k >>> (nb - i)) P)
  | 0, _ => by
    rw [Nat.sub_zero, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hk,
      show mul 0 P = .infinity by rw [Spec.Weierstrass.mul]; simp]
    exact ⟨rfl, hC.one_ne_zero, rfl⟩
  | i + 1, hi => by
    have ih := ladRep_rep hC hP hPr hk i (by omega_using [hi])
    have e : nb - i = nb - (i + 1) + 1 := by omega_using [hi]
    rw [e] at ih
    have h := hC.step hP hPr ih rfl rfl
    by_cases hb : k.testBit (nb - (i + 1))
    · simp only [hb, ↓reduceIte] at h
      simp only [ladRep, hb, ↓reduceIte]
      exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      simp only [ladRep, hb, Bool.false_eq_true, ↓reduceIte]
      exact h

/-- `[n]G = O`, from the ladder's `Z` for `n`. -/
theorem mul_n_of_ladRep (hC : Law C) (hG : onCurve C (G C) = true) {nb : Nat}
    (hk : C.n < 2 ^ nb)
    (hz : (ladRep C (Fin.ofNat C.p C.gx) (Fin.ofNat C.p C.gy) 1 C.n nb nb).2.2 = 0) :
    mul C.n (G C) = .infinity := by
  have h := ladRep_rep hC hG (Px := Fin.ofNat C.p C.gx) (Py := Fin.ofNat C.p C.gy) (Pz := 1)
    ⟨hC.one_ne_zero, (Lean.Grind.Semiring.mul_one _).symm, (Lean.Grind.Semiring.mul_one _).symm⟩
    hk nb (Nat.le_refl _)
  rw [Nat.sub_self, Nat.shiftRight_zero] at h
  exact (h.z_eq_zero_iff).mp hz

/-! ## Evaluating the ladder in the kernel

Keep just the three residues through the recursion. Evaluating the ring
operations on `Fin` at every step spends time reducing projections and
instances. The operations below are definitionally the values of those
operations, so the proof checks the formula against `rcbAdd` by reflexivity. -/

/-- The residues of `rcbAdd`, in the same order as in `Rcb.lean`. -/
def rcbAddN (p : Nat) (a b3 X1 Y1 Z1 X2 Y2 Z2 : Nat) : Nat × Nat × Nat :=
  let t0 := (X1 * X2) % p
  let t1 := (Y1 * Y2) % p
  let t2 := (Z1 * Z2) % p
  let t3 := (X1 + Y1) % p
  let t4 := (X2 + Y2) % p
  let t3 := (t3 * t4) % p
  let t4 := (t0 + t1) % p
  let t3 := ((p - t4) + t3) % p
  let t4 := (X1 + Z1) % p
  let t5 := (X2 + Z2) % p
  let t4 := (t4 * t5) % p
  let t5 := (t0 + t2) % p
  let t4 := ((p - t5) + t4) % p
  let t5 := (Y1 + Z1) % p
  let X3 := (Y2 + Z2) % p
  let t5 := (t5 * X3) % p
  let X3 := (t1 + t2) % p
  let t5 := ((p - X3) + t5) % p
  let Z3 := (a * t4) % p
  let X3 := (b3 * t2) % p
  let Z3 := (X3 + Z3) % p
  let X3 := ((p - Z3) + t1) % p
  let Z3 := (t1 + Z3) % p
  let Y3 := (X3 * Z3) % p
  let t1 := (t0 + t0) % p
  let t1 := (t1 + t0) % p
  let t2 := (a * t2) % p
  let t4 := (b3 * t4) % p
  let t1 := (t1 + t2) % p
  let t2 := ((p - t2) + t0) % p
  let t2 := (a * t2) % p
  let t4 := (t4 + t2) % p
  let t0 := (t1 * t4) % p
  let Y3 := (Y3 + t0) % p
  let t0 := (t5 * t4) % p
  let X3 := (t3 * X3) % p
  let X3 := ((p - t0) + X3) % p
  let t0 := (t3 * t1) % p
  let Z3 := (t5 * Z3) % p
  let Z3 := (Z3 + t0) % p
  (X3, Y3, Z3)

/-- The ladder on residues, with a reduction after every field operation. -/
def ladderN (C : Curve) (x y z k nb : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 1 % C.p, 0)
  | i + 1 =>
    let r := ladderN C x y z k nb i
    let add := rcbAddN C.p (C.a % C.p) (3 * C.b % C.p)
    let d := add r.1 r.2.1 r.2.2 r.1 r.2.1 r.2.2
    if k.testBit (nb - (i + 1)) then add d.1 d.2.1 d.2.2 x y z else d

def coordsN {p : Nat} (r : Fin p × Fin p × Fin p) : Nat × Nat × Nat :=
  (r.1.val, r.2.1.val, r.2.2.val)

theorem coordsN_add {p : Nat} [NeZero p] (a b : Fin p) (r s : Fin p × Fin p × Fin p) :
    coordsN (rcbAdd a b r.1 r.2.1 r.2.2 s.1 s.2.1 s.2.2) =
      rcbAddN p a.val b.val r.1.val r.2.1.val r.2.2.val s.1.val s.2.1.val s.2.2.val := by
  rfl

theorem ladderN_eq (C : Curve) (x y z : Fe C) (k nb i : Nat) :
    ladderN C x.val y.val z.val k nb i = coordsN (ladRep C x y z k nb i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ladderN, ladRep, ih]
    split
    · rw [coordsN_add _ _ _ (x, y, z)]
      rfl
    · rw [coordsN_add]
      rfl

/-- The order certificate checks just the last Z coordinate. -/
def ladZero (C : Curve) (x y z : Fe C) (k nb : Nat) : Bool :=
  (ladderN C x.val y.val z.val k nb nb).2.2 == 0

theorem ladZero_eq (C : Curve) (x y z : Fe C) (k nb : Nat) :
    ladZero C x y z k nb = ((ladRep C x y z k nb nb).2.2 == 0) := by
  rw [ladZero, ladderN_eq]
  rfl

end VG.Proof.Weierstrass
