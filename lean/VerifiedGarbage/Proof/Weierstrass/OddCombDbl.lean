module

public import VerifiedGarbage.Proof.Weierstrass.OddComb
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: the curve's mathematics, which no code depends on (as `OddComb.lean`): editing the comb's code does not rebuild it

/-!
# Multiples of the generator by the comb in two passes: the mathematics

`k G` for an odd `k` from the tables of every other digit's place, `2^(14 l) G` for `l < 38`, and seven doublings: the
first pass adds the odd digits `d_(2l+1)` from the lowest, each from table `l`; their sum `2^7 P₁` once doubled seven times; the
second pass then adds the even digits `d_(2l)` from the lowest, each from table `l`. The digits are Booth's, of seven bits
(`OddComb.lean`).

The sum is the point at infinity until the first digit that is not zero (`inf`): the code then takes that digit's entry for
the sum. Otherwise no addition is of a point and itself, and no sum is the point at infinity: in the first pass, every sum
is less than the digit's term (`p1_abs`); in the second, every sum but the last is odd and less than `n`, as are its
differences with the digits' terms; and the last is the comb's last (`booth_ne`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.OddComb

open VG Spec.Weierstrass VG.Proof.Weierstrass

/-- The first pass's sum of its first `l` digits, `d_1, d_3, …`, at `2^(14 i)`. -/
def p1 (k : Nat) : Nat → Int
  | 0 => 0
  | l + 1 => p1 k l + bdig 7 k (2 * l + 1) * ((2 ^ (14 * l) : Nat) : Int)

/-- The second pass's, of `d_0, d_2, …`. -/
def p2 (k : Nat) : Nat → Int
  | 0 => 0
  | l + 1 => p2 k l + bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int)

/-- The sum of the first `2 l` digits, by passes. -/
theorem bpart_two (k l : Nat) : bpart 7 k (2 * l) = 128 * p1 k l + p2 k l := by
  induction l with
  | zero => simp [bpart_zero, p1, p2]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by omega, bpart_succ, bpart_succ, ih, p1, p2,
      show 7 * (2 * l + 1) = 14 * l + 7 by omega, show 7 * (2 * l) = 14 * l by omega, Nat.pow_add, Int.natCast_mul]
    generalize ((2 ^ (14 * l) : Nat) : Int) = X
    grind

/-- A digit's term is at most `64` times its place. -/
theorem term_abs (k j t : Nat) : (bdig 7 k j * ((2 ^ t : Nat) : Int)).natAbs ≤ 64 * 2 ^ t := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ (bmag_le (w := 7) (by decide) k j)

theorem p1_abs (k l : Nat) : 128 * (p1 k l).natAbs ≤ 2 ^ (14 * l) := by
  induction l with
  | zero => simp [p1]
  | succ l ih =>
    have h := Int.natAbs_add_le (p1 k l) (bdig 7 k (2 * l + 1) * ((2 ^ (14 * l) : Nat) : Int))
    have t := term_abs k (2 * l + 1) (14 * l)
    rw [p1, show 14 * (l + 1) = 14 * l + 14 by omega, Nat.pow_add]
    omega

theorem p2_abs (k l : Nat) : 128 * (p2 k l).natAbs ≤ 2 ^ (14 * l) := by
  induction l with
  | zero => simp [p2]
  | succ l ih =>
    have h := Int.natAbs_add_le (p2 k l) (bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int))
    have t := term_abs k (2 * l) (14 * l)
    rw [p2, show 14 * (l + 1) = 14 * l + 14 by omega, Nat.pow_add]
    omega

/-- The lowest digit of an odd number is odd, and so is the second pass's sum. -/
theorem bdig_zero_odd {k : Nat} (hk : k % 2 = 1) : bdig 7 k 0 % 2 = 1 := by
  have h := bpart_odd (j := 1) hk (Nat.le_refl 1)
  rwa [bpart_succ, bpart_zero, Int.zero_add, show 7 * 0 = 0 from rfl, Nat.pow_zero, Int.natCast_one, Int.mul_one] at h

theorem p2_odd {k : Nat} (hk : k % 2 = 1) : ∀ {l : Nat}, 1 ≤ l → p2 k l % 2 = 1
  | 1, _ => by simpa [p2] using bdig_zero_odd hk
  | l + 2, _ => by
    have ih := p2_odd hk (l := l + 1) (by omega)
    rw [p2, show 14 * (l + 1) = 14 * l + 13 + 1 by omega, Nat.pow_succ, Int.natCast_mul]
    generalize ((2 ^ (14 * l + 13) : Nat) : Int) = X
    rw [← Int.mul_assoc]
    generalize bdig 7 k (2 * (l + 1)) * X = Y
    omega

/-! ## A digit's entry -/

/-- A term `d 2^t`, as the entry of `|d|` reflected for a negative digit. -/
theorem sgn_term (C : Curve) (k j t : Nat) :
    (if bcar 7 k (j + 1) = 1 then negPt (mul (bmag 7 k j * 2 ^ t) (G C)) else mul (bmag 7 k j * 2 ^ t) (G C)) =
      zmul (bdig 7 k j * ((2 ^ t : Nat) : Int)) (G C) := by
  have hP := Nat.two_pow_pos t
  unfold zmul
  rcases bdig_cases (w := 7) (by decide) k j with ⟨h1, -, h⟩ | ⟨h0, h⟩
  · have hm : bmag 7 k j = 2 ^ 7 - (combWin 7 k j + bcar 7 k j) := by
      unfold bmag; rw [h, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [h1, ↓reduceIte]
    rw [h, ← hm]
    by_cases h0 : bmag 7 k j = 0
    · rw [h0]
      simp only [Int.natCast_zero, Int.neg_zero, Int.zero_mul, Int.le_refl, ↓reduceIte, Int.toNat_zero, Nat.zero_mul]
      rw [show mul 0 (G C) = .infinity by rw [Spec.Weierstrass.mul]; simp]
      rfl
    · have e : -(-((bmag 7 k j : Nat) : Int) * ((2 ^ t : Nat) : Int)) = ((bmag 7 k j * 2 ^ t : Nat) : Int) := by
        rw [Int.neg_mul, Int.neg_neg, Int.natCast_mul]
      have hneg : ¬ (0 ≤ -((bmag 7 k j : Nat) : Int) * ((2 ^ t : Nat) : Int)) := by
        rw [Int.neg_mul, ← Int.natCast_mul]
        have : 0 < bmag 7 k j * 2 ^ t := Nat.mul_pos (by omega) hP
        omega
      simp only [hneg, ↓reduceIte]
      rw [e, Int.toNat_natCast]
  · have hm : bmag 7 k j = combWin 7 k j + bcar 7 k j := by
      unfold bmag; rw [h, Int.natAbs_natCast]
    simp only [h0, Nat.zero_ne_one, ↓reduceIte]
    rw [h, ← hm, ← Int.natCast_mul]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

section
variable {C : Curve}

/-- What the two passes need of the curve, the tables and the scalar. -/
structure HypP (C : Curve) (kmax : Nat) (xy : Nat → Nat → Fe C × Fe C) (k : Nat) : Prop where
  law : Law C
  am3 : AM3 C
  gen : onCurve C (G C) = true
  booth : BoothOk C 7 75 kmax
  ord : 2 ^ 520 ≤ C.n
  odd : k % 2 = 1
  lt : k < kmax
  rep : ∀ l < 38, ∀ e < 64, Rep C (xy l e).1 (xy l e).2 1 (combPtW C 7 (2 * l) (e + 1))

variable {kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} {k : Nat}

/-- Digit `j`'s entry in table `l`, with its sign, is its term at `2^(14 l)`. -/
theorem HypP.ent (h : HypP C kmax xy k) {l : Nat} (hl : l < 38) (j : Nat) (h0 : bmag 7 k j ≠ 0) :
    Rep C (xy l (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy l (ei k j)).2) 1
      (zmul (bdig 7 k j * ((2 ^ (14 * l) : Nat) : Int)) (G C)) := by
  have r := h.rep l hl (ei k j) (ei_lt k j)
  rw [show ei k j + 1 = bmag 7 k j by unfold ei; rw [ite_eq_right h0]; omega] at r
  rw [← sgn_term]
  unfold combPtW at r
  rw [show 7 * (2 * l) = 14 * l by omega] at r
  unfold sgn
  by_cases h1 : bcar 7 k (j + 1) = 1
  · rw [ite_eq_left h1, decide_eq_true h1, ite_eq_left rfl]; exact r.negY
  · rw [ite_eq_right h1, decide_eq_false h1, ite_eq_right (by decide)]; exact r

/-- Multiples of `G` by integers that differ by less than `n`, but not by `0`, differ. -/
theorem pow520 : (2 : Nat) ^ 520 = 2 ^ 504 * 65536 := by
  have := Nat.pow_add 2 504 16
  simp only [Nat.reduceAdd] at this
  rw [show (2 : Nat) ^ 16 = 65536 from rfl] at this
  exact this

theorem HypP.zmul_ne (h : HypP C kmax xy k) {Q : Nat} (hQ : 2 ^ 504 = Q) {a b : Int} (hab : a ≠ b) (hl : (a - b).natAbs < Q * 65536) :
    zmul a (G C) ≠ zmul b (G C) := fun e => by
  have hd := h.law.zmul_dvd h.gen h.booth.n h.booth.n0 h.booth.cop e
  have hn := h.ord
  rw [pow520, hQ] at hn
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_of_lt_of_le hl hn)
  omega

theorem HypP.zmul_ne_inf (h : HypP C kmax xy k) {Q : Nat} (hQ : 2 ^ 504 = Q) {a : Int} (ha : a ≠ 0) (hl : a.natAbs < Q * 65536) : zmul a (G C) ≠ .infinity := by
  have e : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  rw [← e]
  exact h.zmul_ne hQ ha (by rwa [Int.sub_zero])

end

/-! ## A step of either pass -/

section
variable {C : Curve}

/-- The sum `a G`, or the point at infinity with `a = 0` while `inf`: `B` is the accumulator but while `inf`. -/
def Inv (C : Curve) (a : Int) (inf : Bool) (B : J3 C.p) : Prop :=
  (inf = true → a = 0) ∧ (inf = false → a ≠ 0 ∧ InvJ C B.X B.Y B.Z (zmul a (G C)))

/-- The accumulator after a digit's step: kept for a zero digit (`z`), else the entry while `inf`, else the sum. -/
def J3.step (B : J3 C.p) (z inf : Bool) (x y : Fe C) : J3 C.p :=
  if z then B else if inf then ⟨x, y, 1⟩ else B.next (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X)

/-- A step adds the digit's term `b`, from its entry `(x, y)`, if the sum is neither it nor the point at infinity. -/
theorem Inv.step (hC : Law C) (ha : AM3 C) (hG : onCurve C (G C) = true) {a b : Int} {inf z : Bool} {B : J3 C.p}
    (h : Inv C a inf B) (hz : z = decide (b = 0)) {x y : Fe C} (he : b ≠ 0 → Rep C x y 1 (zmul b (G C)))
    (hne : inf = false → b ≠ 0 → zmul a (G C) ≠ zmul b (G C) ∧ zmul a (G C) ≠ .infinity ∧ a + b ≠ 0) :
    Inv C (a + b) (inf && z) (B.step z inf x y) := by
  subst hz
  unfold J3.step
  by_cases hb : b = 0
  · simp only [hb, decide_true, Bool.and_true, ite_true, Int.add_zero]; exact h
  · simp only [hb, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
    have r := he hb
    have on : onCurve C (zmul b (G C)) = true := hC.onCurve_zmul hG _
    have e : zmul (a + b) (G C) = Spec.Weierstrass.add (zmul a (G C)) (zmul b (G C)) := (hC.add_zmul hG a b).symm
    cases inf with
    | true =>
      have a0 := h.1 rfl
      subst a0
      refine ⟨(fun c => nomatch c), fun _ => ⟨by simpa using hb, ?_⟩⟩
      simp only [ite_true, Int.zero_add]
      rw [rep1 hC r]; exact InvJ.affine hC x y
    | false =>
      obtain ⟨a0, hA⟩ := h.2 rfl
      obtain ⟨ne, ni, ns⟩ := hne rfl hb
      refine ⟨(fun c => nomatch c), fun _ => ⟨ns, ?_⟩⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [rep1 hC r] at ne on
      have := InvJ.madd hC ha (hC.onCurve_zmul hG _) on hA (fun hz => ni (InvJ.eq_infinity (hz ▸ hA))) ne
      rw [← J3.next_eq B x y, ← rep1 hC r, ← e] at this
      exact this

/-- Seven doublings, of `2^7 a`, or while `inf` of anything. -/
def J3.dbl (B : J3 C.p) : J3 C.p := ⟨(dblJF B.X B.Y B.Z).1, (dblJF B.X B.Y B.Z).2.1, (dblJF B.X B.Y B.Z).2.2⟩

/-- The accumulator `(X, Y, Z², Z³)` as Jacobian coordinates `(X Z⁴, Y Z⁶, Z³)`: the same point, scaled by `Z²`. -/
theorem Inv.toJ (hC : Law C) {a : Int} {inf : Bool} {A : J3 C.p} (h : Inv C a inf A) :
    Inv C a inf ⟨A.X * (A.Z * A.Z * (A.Z * A.Z)), A.Y * (A.Z * A.Z * A.Z * (A.Z * A.Z * A.Z)), A.Z * A.Z * A.Z⟩ := by
  refine ⟨h.1, fun c => ?_⟩
  obtain ⟨a0, hJ⟩ := h.2 c
  refine ⟨a0, ?_⟩
  by_cases hZ : A.Z = 0
  · exact Or.inl ⟨(hJ.z_zero_iff hC).mp hZ, by rw [hZ]; grind⟩
  · exact hJ.rescale hC (l := A.Z * A.Z) (m := 1) (hC.mul_ne_zero hZ hZ) hC.one_ne_zero (by grind) (by grind) (by grind)

theorem Inv.dbl (hC : Law C) (ha : AM3 C) (hG : onCurve C (G C) = true) {a : Int} {inf : Bool} {B : J3 C.p} (h : Inv C a inf B) :
    Inv C (2 * a) inf B.dbl := by
  refine ⟨fun c => by rw [h.1 c]; rfl, fun c => ?_⟩
  obtain ⟨a0, hA⟩ := h.2 c
  refine ⟨by omega, ?_⟩
  have := InvJ.dbl hC ha (hC.onCurve_zmul hG _) hA
  rwa [hC.add_zmul hG, show a + a = 2 * a by omega] at this

end

/-! ## The passes -/

section
variable {C : Curve} {kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} {k : Nat}

theorem pow518 : (2 : Nat) ^ 518 = 2 ^ 504 * 16384 := by
  have := Nat.pow_add 2 504 14
  simp only [Nat.reduceAdd] at this
  rw [show (2 : Nat) ^ 14 = 16384 from rfl] at this
  exact this

theorem pow_le504 {l : Nat} (hl : l ≤ 36) : 2 ^ (14 * l) ≤ 2 ^ 504 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 14 * l ≤ 504 by omega)
  exact this

/-- A step of the first pass, for digit `2 l + 1`. -/
theorem HypP.step1' (h : HypP C kmax xy k) {l : Nat} (hl : l < 37) {inf z : Bool} {B : J3 C.p} (I : Inv C (p1 k l) inf B)
    (hz : z = decide (bmag 7 k (2 * l + 1) = 0)) :
    Inv C (p1 k (l + 1)) (inf && z) (B.step z inf (xy l (ei k (2 * l + 1))).1 (sgn (decide (bcar 7 k (2 * l + 1 + 1) = 1)) (xy l (ei k (2 * l + 1))).2)) := by
  have hb := term_abs k (2 * l + 1) (14 * l)
  have ha := p1_abs k l
  have hp := pow_le504 (l := l) (by omega)
  have e0 : bmag 7 k (2 * l + 1) = 0 ↔ bdig 7 k (2 * l + 1) * ((2 ^ (14 * l) : Nat) : Int) = 0 := by
    rw [Int.mul_eq_zero, bmag, Int.natAbs_eq_zero]; have := Nat.two_pow_pos (14 * l); omega
  refine Inv.step h.law h.am3 h.gen I (by rw [hz]; exact decide_eq_decide.mpr e0) (fun hb0 => h.ent (by omega) _ (fun c => hb0 (e0.1 c))) fun i hb0 => ?_
  have a0 := (I.2 i).1
  -- `|a| < 2^(14 l) ≤ |b|`.
  have hb1 : 2 ^ (14 * l) ≤ (bdig 7 k (2 * l + 1) * ((2 ^ (14 * l) : Nat) : Int)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun c => hb0 (e0.1 c))
  generalize bdig 7 k (2 * l + 1) * ((2 ^ (14 * l) : Nat) : Int) = b at *
  generalize p1 k l = a at *
  generalize 2 ^ (14 * l) = P at *
  generalize hQ : 2 ^ 504 = Q at *
  exact ⟨h.zmul_ne hQ (by omega) (by omega), h.zmul_ne_inf hQ a0 (by omega), by omega⟩

/-- Digit 75 is zero: the scalar is below `2^524`. -/
theorem HypP.bmag75 (h : HypP C kmax xy k) : bmag 7 k 75 = 0 := by
  have k1 := Nat.lt_of_lt_of_le h.lt h.booth.kmax
  have hle := Nat.pow_le_pow_right (n := 2) (by decide) (show 7 * 75 - 1 ≤ 7 * 76 - 1 by decide)
  have k2 : k < 2 ^ (7 * 76 - 1) := Nat.lt_of_lt_of_le k1 hle
  have e1 := bpart_top (w := 7) (J := 75) (by decide) k1
  have e2 := bpart_top (w := 7) (J := 76) (by decide) k2
  have e := bpart_succ 7 k 75
  rw [e1, e2] at e
  have hP := Nat.two_pow_pos (7 * 75)
  have : bdig 7 k 75 = 0 := by
    rcases Int.mul_eq_zero.mp (show bdig 7 k 75 * ((2 ^ (7 * 75) : Nat) : Int) = 0 by omega) with h | h
    · exact h
    · omega
  rw [bmag, this]; rfl

theorem HypP.step1 (h : HypP C kmax xy k) {l : Nat} (hl : l < 38) {inf z : Bool} {B : J3 C.p} (I : Inv C (p1 k l) inf B)
    (hz : z = decide (bmag 7 k (2 * l + 1) = 0)) :
    Inv C (p1 k (l + 1)) (inf && z) (B.step z inf (xy l (ei k (2 * l + 1))).1 (sgn (decide (bcar 7 k (2 * l + 1 + 1) = 1)) (xy l (ei k (2 * l + 1))).2)) := by
  by_cases ht : l = 37
  · subst ht
    have h0 := h.bmag75
    have hz' : z = true := by rw [hz]; exact decide_eq_true h0
    subst hz'
    have hd : bdig 7 k 75 = 0 := by unfold bmag at h0; omega
    rw [p1, show 2 * 37 + 1 = 75 from rfl, hd, Int.zero_mul, Int.add_zero, Bool.and_true]
    exact I
  · exact h.step1' (by omega) I hz

/-- A pass's steps: `a` its sums, `o` whether its digits are the odd ones. -/
def PassOk (C : Curve) (xy : Nat → Nat → Fe C × Fe C) (k o : Nat) (a : Nat → Int) : Prop :=
  ∀ l < 38, ∀ {inf z : Bool} {B : J3 C.p}, Inv C (a l) inf B → z = decide (bmag 7 k (2 * l + o) = 0) →
    Inv C (a (l + 1)) (inf && z) (B.step z inf (xy l (ei k (2 * l + o))).1 (sgn (decide (bcar 7 k (2 * l + o + 1) = 1)) (xy l (ei k (2 * l + o))).2))

theorem HypP.pass1 (h : HypP C kmax xy k) : PassOk C xy k 1 (p1 k) := fun _ hl _ _ _ I hz => h.step1 hl I hz

theorem HypP.p1_38 (h : HypP C kmax xy k) : p1 k 38 = p1 k 37 := by
  have h0 := h.bmag75
  have hd : bdig 7 k 75 = 0 := by unfold bmag at h0; omega
  rw [p1, show 2 * 37 + 1 = 75 from rfl, hd, Int.zero_mul, Int.add_zero]

/-- The first pass's sum doubled seven times. -/
def a2 (k l : Nat) : Int := 128 * p1 k 37 + p2 k l

theorem a2_succ (k l : Nat) : a2 k (l + 1) = a2 k l + bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int) := by
  unfold a2; rw [p2]; omega

theorem a2_top (k : Nat) : a2 k 37 = bpart 7 k 74 := by rw [a2, show 74 = 2 * 37 from rfl, bpart_two]

/-- A step of the second pass, for digit `2 l`. -/
theorem HypP.step2 (h : HypP C kmax xy k) {l : Nat} (hl : l < 38) {inf z : Bool} {B : J3 C.p} (I : Inv C (a2 k l) inf B)
    (hz : z = decide (bmag 7 k (2 * l) = 0)) :
    Inv C (a2 k (l + 1)) (inf && z) (B.step z inf (xy l (ei k (2 * l))).1 (sgn (decide (bcar 7 k (2 * l + 1) = 1)) (xy l (ei k (2 * l))).2)) := by
  have e0 : bmag 7 k (2 * l) = 0 ↔ bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int) = 0 := by
    rw [Int.mul_eq_zero, bmag, Int.natAbs_eq_zero]; have := Nat.two_pow_pos (14 * l); omega
  rw [a2_succ]
  refine Inv.step h.law h.am3 h.gen I (by rw [hz]; exact decide_eq_decide.mpr e0) (fun hb0 => h.ent hl _ (fun c => hb0 (e0.1 c))) fun i hb0 => ?_
  have a0 := (I.2 i).1
  have hm : bmag 7 k (2 * l) ≠ 0 := fun c => hb0 (e0.1 c)
  by_cases ht : l = 37
  · -- The last digit: the comb's last addition.
    subst ht
    have hB := h.booth
    have hpart := bpart_abs_le (w := 7) (by decide) k (j := 74) (by decide)
    have hodd' := bpart_odd (j := 75) h.odd (by decide)
    rw [bpart_succ] at hodd'
    rw [a2_top]
    have hne := booth_ne h.law h.gen hB.n hB.n0 hB.cop hB.safe (by decide) hB.J2 hB.kmax h.lt (j := 74) (by decide) (by decide) hm
    simp only [Nat.reduceMul, Nat.reduceSub] at hm hodd' hpart hne ⊢
    have hlt := Nat.pow_lt_pow_right (a := 2) (by decide) (show 517 < 520 by decide)
    rw [pow520] at hlt
    have h74 := bpart_odd (j := 74) h.odd (by decide)
    refine ⟨hne, h.zmul_ne_inf rfl (fun c => by rw [c] at h74; exact absurd h74 (by decide)) (Nat.lt_of_le_of_lt hpart hlt),
      fun c => by rw [c] at hodd'; exact absurd hodd' (by decide)⟩
  · have hb := term_abs k (2 * l) (14 * l)
    have h1 := p1_abs k 37
    have h2 := p2_abs k l
    have hp := pow_le504 (l := l) (by omega)
    -- Every sum and difference is odd: `a` but for `l = 0`, where `b` is.
    have hpar : (a2 k l - bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int)) % 2 = 1 ∧
        (a2 k l + bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int)) % 2 = 1 := by
      unfold a2
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · have := bdig_zero_odd h.odd
        simp only [p2, show 2 * 0 = 0 from rfl, Nat.pow_zero, Int.natCast_one, Int.mul_one, Int.add_zero]
        generalize p1 k 37 = c
        omega
      · have := p2_odd h.odd hl0
        rw [show 14 * l = 14 * l - 1 + 1 by omega, Nat.pow_succ, Int.natCast_mul, ← Int.mul_assoc]
        generalize bdig 7 k (2 * l) * ((2 ^ (14 * l - 1) : Nat) : Int) = Y
        generalize p1 k 37 = c
        generalize p2 k l = d at *
        omega
    generalize bdig 7 k (2 * l) * ((2 ^ (14 * l) : Nat) : Int) = b at *
    unfold a2 at *
    generalize p1 k 37 = c at *
    generalize p2 k l = d at *
    generalize 2 ^ (14 * l) = P at *
    simp only [Nat.reduceMul] at h1
    rw [pow518] at h1
    generalize hQ : 2 ^ 504 = Q at *
    exact ⟨h.zmul_ne hQ (by omega) (by omega), h.zmul_ne_inf hQ a0 (by omega), by omega⟩

theorem HypP.pass2 (h : HypP C kmax xy k) : PassOk C xy k 0 (a2 k) := fun _ hl _ _ _ I hz => h.step2 hl I hz

/-- The sums are `k G` at the end. -/
theorem a2_end (h : HypP C kmax xy k) : a2 k 38 = k := by
  have e := bpart_succ 7 k 74
  rw [a2_succ, a2_top]
  simp only [Nat.reduceMul, Nat.reduceAdd] at e ⊢
  rw [← e]
  exact bpart_top (by decide) (Nat.lt_of_lt_of_le h.lt h.booth.kmax)

/-- What the second pass starts with: the first's sum doubled seven times. -/
theorem HypP.p1_dbl (h : HypP C kmax xy k) : 2 * (2 * (2 * (2 * (2 * (2 * (2 * p1 k 38)))))) = a2 k 0 := by
  unfold a2; rw [p2, h.p1_38]; omega

/-- The result: `k G`, its representative in projective coordinates. -/
theorem res_rep2 {k' : Nat} (h : HypP C kmax xy k') {c : Fe C} (hc : c ≠ 0) (hn : C.n % 2 = 1) (h0 : 0 < k) (h1 : k < C.n) (hO : Od C.n k k') {A : J3 C.p}
    (hA : InvJ C A.X A.Y A.Z (zmul (k' : Int) (G C))) {x y z y' : Fe C}
    (hx : x = c * (A.X * (A.Z * A.Z * A.Z))) (hy : y = c * (A.Y * (A.Z * A.Z))) (hz : z = c * (A.Z * A.Z * (A.Z * A.Z * A.Z))) (hy' : y' = if k % 2 = 1 then y else -y) :
    Rep C x y' z (mul k (G C)) := by
  have V := hO.odd hn ⟨h0, h1⟩
  rw [zmul_natCast] at hA
  have hne : mul k' (G C) ≠ .infinity := fun hi => by
    have e : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have hd := h.law.zmul_dvd h.gen h.booth.n h.booth.n0 h.booth.cop (((zmul_natCast k' _).trans hi).trans e.symm)
    rw [Int.sub_zero] at hd
    have := Nat.le_of_dvd (by have := V.1; omega) (Int.natCast_dvd_natCast.1 hd)
    exact absurd V.2 (Nat.not_lt.2 this)
  have r := out_rep h.law hc hA hne hx hy hz
  unfold Od at hO
  by_cases ho : k % 2 = 1
  · rw [ite_eq_left ho] at hO hy'
    rw [hy', ← hO]; exact r
  · rw [ite_eq_right ho] at hO hy'
    rw [hy', ← mul_neg_n h.law h.gen h.booth.n h1, show C.n - k = k' from hO.symm]
    exact r.negY

end

end VG.Proof.Weierstrass.OddComb
