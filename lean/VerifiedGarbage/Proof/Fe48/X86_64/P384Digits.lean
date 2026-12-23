module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Spec.P384

-- separate module: the kernel's checks of the comb's exceptional cases (tens of seconds), built in parallel with the items

/-!
# The P-384 comb's points as signed digits

Every point of the comb's tree is a multiple of `P` that is a signed sum of the scalar's digits: `wsum B l`, for a list
`l` of terms `(b, e, c)`, each `c ε_b 2^e` with `ε_b = ±1` the sign of bit `b` of `B`. A chord's two points have distinct
abscissas when neither multiple, nor their sum or difference, is a multiple of `n`, and `wchk` checks that of a list
of terms whatever the scalar: its lowest power of two has an odd coefficient, and the sum of every term's magnitude
is below `n` times that power.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Digits

open VG.Proof.Weierstrass

/-- The signed sum of the terms `l` for the scalar `B`. -/
def wsum (B : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (b, e, c) :: l => c * hEps B b * 2 ^ e + wsum B l

/-- The terms negated. -/
def wneg (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.map fun x => (x.1, x.2.1, -x.2.2)

/-- The terms doubled. -/
def wdbl (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.map fun x => (x.1, x.2.1 + 1, x.2.2)

theorem wsum_append (B : Nat) : ∀ a b : List (Nat × Nat × Int), wsum B (a ++ b) = wsum B a + wsum B b
  | [], _ => by simp [wsum]
  | (_, _, _) :: a, b => by simp only [List.cons_append, wsum, wsum_append B a b]; grind

theorem wsum_neg (B : Nat) : ∀ l : List (Nat × Nat × Int), wsum B (wneg l) = -wsum B l
  | [] => rfl
  | (_, _, _) :: l => by simp only [wneg, List.map_cons, wsum] at *; rw [← wneg, wsum_neg B l]; grind

theorem wsum_dbl (B : Nat) : ∀ l : List (Nat × Nat × Int), wsum B (wdbl l) = 2 * wsum B l
  | [] => rfl
  | (_, _, _) :: l => by
    simp only [wdbl, List.map_cons, wsum] at *; rw [← wdbl, wsum_dbl B l, Int.pow_succ]; grind

/-! ## Checking a list of terms -/

/-- The sum of the terms' magnitudes. -/
def wabs : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (_, e, c) :: l => c.natAbs * 2 ^ e + wabs l

/-- The sum of the coefficients of the terms of `2^p`. -/
def wcoef (p : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (_, e, c) :: l => (bif e == p then c else 0) + wcoef p l

/-- The lowest power of two of the terms. -/
def wmin : List (Nat × Nat × Int) → Nat
  | [] => 0
  | [(_, e, _)] => e
  | (_, e, _) :: l => min e (wmin l)

/-- `wsum B l` is never a multiple of `n`: all terms at or above `2^p`, an odd coefficient of `2^p`, and magnitudes
below `n 2^p`. -/
def wchkAt (n p : Nat) (l : List (Nat × Nat × Int)) : Bool :=
  l.all (fun x => p ≤ x.2.1) && wcoef p l % 2 == 1 && decide (wabs l < n * 2 ^ p)

theorem wsum_bound (B : Nat) : ∀ l : List (Nat × Nat × Int), -(wabs l : Int) ≤ wsum B l ∧ wsum B l ≤ wabs l
  | [] => by simp [wsum, wabs]
  | (b, e, c) :: l => by
    obtain ⟨h1, h2⟩ := wsum_bound B l
    have he : hEps B b = 1 ∨ hEps B b = -1 := by unfold hEps; split <;> simp
    simp only [wsum, wabs, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
    have hm : 0 ≤ ((c.natAbs : Nat) : Int) * 2 ^ e := Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
    have e1 : c * hEps B b * 2 ^ e = ((c.natAbs : Nat) : Int) * 2 ^ e ∨
        c * hEps B b * 2 ^ e = -(((c.natAbs : Nat) : Int) * 2 ^ e) := by
      rcases Int.natAbs_eq c with h | h <;> rcases he with he | he <;> rw [he] <;>
        conv => lhs; rw [h]
      all_goals first | (left; grind) | (right; grind)
    generalize ((c.natAbs : Nat) : Int) * 2 ^ e = t at hm e1
    omega_using [h1, h2, hm, e1]

/-- The terms divided by `2^p`. -/
def wsh (B p : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (b, e, c) :: l => c * hEps B b * 2 ^ (e - p) + wsh B p l

theorem wsum_sh (B p : Nat) : ∀ l : List (Nat × Nat × Int), l.all (fun x => p ≤ x.2.1) = true →
    wsum B l = 2 ^ p * wsh B p l
  | [] => fun _ => rfl
  | (b, e, c) :: l => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [wsum, wsh, wsum_sh B p l h.2]
    have : (2 : Int) ^ e = 2 ^ p * 2 ^ (e - p) := by rw [← Int.pow_add]; congr 1; omega_using [h.1]
    rw [this]; grind

theorem wsh_coef (B p : Nat) : ∀ l : List (Nat × Nat × Int), l.all (fun x => p ≤ x.2.1) = true →
    ∃ x, wsh B p l = wcoef p l + 2 * x
  | [] => fun _ => ⟨0, rfl⟩
  | (b, e, c) :: l => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx⟩ := wsh_coef B p l h.2
    have he : hEps B b = 1 ∨ hEps B b = -1 := by unfold hEps; split <;> simp
    simp only [wsh, wcoef, hx]
    by_cases hep : e = p
    · subst hep
      rw [Nat.sub_self, Int.pow_zero, beq_self_eq_true, Bool.cond_true]
      rcases he with he | he <;> rw [he]
      · exact ⟨x, by grind⟩
      · exact ⟨x - c, by grind⟩
    · rw [show (e == p) = false from beq_false_of_ne hep, Bool.cond_false]
      · obtain ⟨q, hq⟩ : ∃ q, e - p = q + 1 := ⟨e - p - 1, by omega_using [hep, h.1]⟩
        rw [hq, Int.pow_succ]
        exact ⟨x + c * hEps B b * 2 ^ q, by grind⟩

/-- A checked list of terms is never a multiple of `n`, whatever the scalar. -/
theorem wchkAt_ok {n p : Nat} {l : List (Nat × Nat × Int)} (hn : n % 2 = 1) (h : wchkAt n p l = true) (B : Nat) :
    ¬ (n : Int) ∣ wsum B l := by
  simp only [wchkAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hall, hodd⟩, hlt⟩ := h
  rw [wsum_sh B p l hall]
  intro hd
  have hd' := dvd_of_dvd_two_pow hn p hd
  obtain ⟨x, hx⟩ := wsh_coef B p l hall
  have hb := wsum_bound B l
  rw [wsum_sh B p l hall] at hb
  have hp : (0 : Int) < 2 ^ p := Int.pow_pos (by decide)
  have hlt' : (wabs l : Int) < n * 2 ^ p := by
    have := Int.ofNat_lt.mpr hlt; rwa [Int.natCast_mul, Int.natCast_pow] at this
  have h1 : -(n : Int) < wsh B p l := by
    by_contra hc
    have : 2 ^ p * wsh B p l ≤ 2 ^ p * -(n : Int) := Int.mul_le_mul_of_nonneg_left (by omega_using [hc]) (by omega_using [hp])
    have e1 := Int.mul_comm (2 ^ p) (n : Int)
    rw [Int.mul_neg] at this; omega_using [this, hb.1, hlt', e1]
  have h2 : wsh B p l < n := by
    by_contra hc
    have : 2 ^ p * (n : Int) ≤ 2 ^ p * wsh B p l := Int.mul_le_mul_of_nonneg_left (by omega_using [hc]) (by omega_using [hp])
    have e1 := Int.mul_comm (2 ^ p) (n : Int)
    omega_using [this, hb.2, hlt', e1]
  exact not_dvd_of_odd (by omega_using [hx, hodd]) h1 h2 hd'

/-- The terms below `2^P`. -/
def wbelow (P : Nat) (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.filter fun x => x.2.1 < P

/-- `wsum B l` is never a multiple of `n`: all terms at most `2^P`, those of `2^P` of the bit `b`, their coefficients'
sum `c` not zero and larger than all the others' (times `2^P`), and magnitudes below `n`. -/
def wtopAt (n P b : Nat) (l : List (Nat × Nat × Int)) : Bool :=
  l.all (fun x => x.2.1 ≤ P && (x.2.1 != P || x.1 == b)) && wcoef P l != 0 &&
    decide (wabs (wbelow P l) < (wcoef P l).natAbs * 2 ^ P) && decide (wabs l < n)

theorem wsum_top (B P b : Nat) : ∀ l : List (Nat × Nat × Int),
    l.all (fun x => x.2.1 ≤ P && (x.2.1 != P || x.1 == b)) = true →
    wsum B l = wcoef P l * hEps B b * 2 ^ P + wsum B (wbelow P l)
  | [] => fun _ => by simp [wsum, wcoef, wbelow]
  | (b', e, c) :: l => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      decide_eq_true_eq] at h
    have ih := wsum_top B P b l (by simpa using h.2)
    simp only [wsum, wcoef, wbelow, List.filter_cons]
    by_cases he : e = P
    · obtain rfl : b' = b := h.1.2.resolve_left (fun h' => h' he)
      subst he
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih, wbelow]; grind
    · have hlt : e < P := by omega_using [h.1.1, he]
      simp only [show (e == P) = false from beq_false_of_ne he, Bool.cond_false, hlt, decide_true, ↓reduceIte, wsum]
      rw [ih, wbelow]; grind

theorem wtopAt_ok {n P b : Nat} {l : List (Nat × Nat × Int)} (h : wtopAt n P b l = true) (B : Nat) :
    ¬ (n : Int) ∣ wsum B l := by
  simp only [wtopAt, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hall, h0⟩, hdom⟩, hlt⟩ := h
  have hv := wsum_top B P b l hall
  have hb := wsum_bound B (wbelow P l)
  have hb' := wsum_bound B l
  have he : hEps B b = 1 ∨ hEps B b = -1 := by unfold hEps; split <;> simp
  have hdom' : (wabs (wbelow P l) : Int) < (wcoef P l).natAbs * 2 ^ P := by
    have := Int.ofNat_lt.mpr hdom; rwa [Int.natCast_mul, Int.natCast_pow] at this
  have hne : wsum B l ≠ 0 := by
    rw [hv]
    have hc : ((wcoef P l).natAbs : Int) * 2 ^ P = wcoef P l * 2 ^ P ∨
        ((wcoef P l).natAbs : Int) * 2 ^ P = -(wcoef P l * 2 ^ P) := by
      rcases Int.natAbs_eq (wcoef P l) with h | h
      · left; conv => rhs; rw [h]
      · right; conv => rhs; rw [h]
        grind
    rcases he with he | he <;> rw [he] <;>
      generalize ((wcoef P l).natAbs : Int) * 2 ^ P = A at hc hdom' <;>
      generalize wcoef P l * 2 ^ P = W at hc <;>
      grind
  rintro ⟨x, hx⟩
  rcases Int.lt_trichotomy x 0 with h | h | h
  · have : (n : Int) * x ≤ -n := by
      have := Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega_using [h]) (Int.natCast_nonneg n)
      omega_using [this]
    omega_using [this, hb'.1, hlt, hx]
  · subst h; exact hne (by rw [hx, Int.mul_zero])
  · have : (n : Int) ≤ n * x := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega_using [h]) (Int.natCast_nonneg n)
      omega_using [this]
    omega_using [this, hb'.2, hlt, hx]

/-- The highest power of two of the terms. -/
def wmax : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (_, e, _) :: l => max e (wmax l)

/-- The bit of the first term of `2^P`. -/
def wbitAt (P : Nat) : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (b, e, _) :: l => bif e == P then b else wbitAt P l

/-- Either check. -/
def wchk (n : Nat) (l : List (Nat × Nat × Int)) : Bool :=
  wchkAt n (wmin l) l || wtopAt n (wmax l) (wbitAt (wmax l) l) l

theorem wchk_ok {n : Nat} {l : List (Nat × Nat × Int)} (hn : n % 2 = 1) (h : wchk n l = true) (B : Nat) :
    ¬ (n : Int) ∣ wsum B l := by
  simp only [wchk, Bool.or_eq_true] at h
  rcases h with h | h
  · exact wchkAt_ok hn h B
  · exact wtopAt_ok h B

/-! ## The whole sum -/

/-- The weight of bit `b` in the terms. -/
def wphi (b : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (b', e, c) :: l => (if b' = b then c * ((2 ^ e : Nat) : Int) else 0) + wphi b l

theorem isum_ind (v : Int) {b : Nat} : ∀ N, isum (fun x => if x = b then v else 0) N = if b < N then v else 0
  | 0 => rfl
  | N + 1 => by
    rw [isum, isum_ind v N]
    by_cases h1 : b < N <;> by_cases h2 : N = b
    · omega_using [h1, h2]
    · have : b < N + 1 := by omega_using [h1]
      simp [h1, h2, this]
    · subst h2; simp
    · have : ¬ b < N + 1 := by omega_using [h1, h2]
      simp [h1, h2, this]

/-- The sum is that of the bits' signs, each times its weight. -/
theorem wsum_phi (B N : Nat) : ∀ l : List (Nat × Nat × Int), l.all (fun x => x.1 < N) = true →
    wsum B l = isum (fun b => hEps B b * wphi b l) N
  | [] => fun _ => (isum_congr (fun x _ => by simp [wphi])).trans (isum_zero_fn N) |>.symm
  | (b, e, c) :: l => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have e1 : ∀ x, hEps B x * wphi x ((b, e, c) :: l) =
        (if x = b then c * hEps B b * 2 ^ e else 0) + hEps B x * wphi x l := fun x => by
      simp only [wphi]
      by_cases hx : x = b
      · subst hx; rw [ite_eq_left rfl, ite_eq_left rfl, Int.natCast_pow]; grind
      · rw [ite_eq_right hx, ite_eq_right (Ne.symm hx)]; grind
    rw [isum_congr (fun x _ => e1 x), isum_add_fn, isum_ind, ite_eq_left h.1, wsum, wsum_phi B N l h.2]

/-! ## The comb's terms -/

namespace W

/-- The sign of leaf `i` of lane `k`: lanes but 1 negated, and the leaves of the second row negated again. -/
def sgn (k i : Nat) : Int := if (k != 1) != decide (8 ≤ i) then -1 else 1

/-- Leaf `i` of lane `k`: the digit of table `i % 8` in round `i / 8 + 2 k`, `hDig B 6 8 (i % 8) (i / 8 + 2 k)`. -/
def leaf (k i : Nat) : List (Nat × Nat × Int) :=
  (List.range 6).map fun j => ((i % 8 * 6 + j) * 8 + (i / 8 + 2 * k), (i % 8 * 6 + j) * 8, sgn k i)

/-- `−(a + b)`. -/
def nadd (a b : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := wneg (a ++ b)

def S1 (k j : Nat) := nadd (leaf k (8 + 2 * j + 0)) (leaf k (8 + 2 * j + 1))
def S2 (k j : Nat) := nadd (S1 k (2 * j + 0)) (S1 k (2 * j + 1))
def R1 (k j : Nat) := nadd (leaf k (0 + 2 * j + 0)) (leaf k (0 + 2 * j + 1))
def A (k : Nat) := nadd (S2 k 0) (S2 k 1)
def UV (k j : Nat) := nadd (R1 k (2 * j + 0)) (R1 k (2 * j + 1))
def LL (k j : Nat) := nadd (A k) (UV k j)
def Bp (k : Nat) := nadd (LL k 0) (LL k 1)

/-- `−(4 r + t)`. -/
def join (r t : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := wneg (wdbl (wdbl r) ++ t)

def J1 := join (Bp 3) (Bp 2)
def J2 := join J1 (Bp 1)
def J3 := join J2 (Bp 0)

/-- Two points of distinct abscissas: neither multiple, their difference nor their sum a multiple of `n`. -/
def pairOk (n : Nat) (a b : List (Nat × Nat × Int)) : Bool :=
  wchk n a && wchk n b && wchk n (a ++ wneg b) && wchk n (a ++ b)

/-- Every chord of lane `k`. -/
def laneOk (n k : Nat) : Bool :=
  (List.range 4).all (fun j => pairOk n (leaf k (8 + 2 * j + 0)) (leaf k (8 + 2 * j + 1)) &&
    pairOk n (leaf k (0 + 2 * j + 0)) (leaf k (0 + 2 * j + 1))) &&
  (List.range 2).all (fun j => pairOk n (S1 k (2 * j + 0)) (S1 k (2 * j + 1)) &&
    pairOk n (R1 k (2 * j + 0)) (R1 k (2 * j + 1)) && pairOk n (A k) (UV k j)) &&
  pairOk n (S2 k 0) (S2 k 1) && pairOk n (LL k 0) (LL k 1)

/-- What a join needs, but the multiple of its result. -/
def joinOk (n : Nat) (r t : List (Nat × Nat × Int)) : Bool :=
  wchk n r && pairOk n (wdbl r) t && wchk n (wdbl r ++ t)

/-- Every check of the comb. -/
def combOk (n : Nat) : Bool :=
  (List.range 4).all (laneOk n) && joinOk n (Bp 3) (Bp 2) && joinOk n J1 (Bp 1) && joinOk n J2 (Bp 0) &&
    wchk n J1 && wchk n J2

end W

/-! ## The comb's sum -/

theorem wsum_range (B : Nat) (f g : Nat → Nat) (c : Int) : ∀ t,
    wsum B ((List.range t).map fun j => (f j, g j, c)) = c * isum (fun j => hEps B (f j) * 2 ^ (g j)) t
  | 0 => by simp [wsum, isum]
  | t + 1 => by
    rw [List.range_succ, List.map_append, wsum_append, wsum_range B f g c t, isum]
    simp only [List.map_cons, List.map_nil, wsum]; grind

theorem wsum_leaf (B k i : Nat) : wsum B (W.leaf k i) = W.sgn k i * hDig B 6 8 (i % 8) (i / 8 + 2 * k) := by
  rw [W.leaf, wsum_range]; rfl

/-- The comb's terms are every bit's sign, the scalar `2 B + 1 − 2^384`. -/
theorem wsum_J3 (B : Nat) : wsum B W.J3 = hHi B 6 8 8 0 := by
  simp only [W.J3, W.J2, W.J1, W.join, W.Bp, W.LL, W.A, W.UV, W.S2, W.S1, W.R1, W.nadd, wsum_neg, wsum_dbl,
    wsum_append, wsum_leaf, W.sgn, hHi, hRound, isum, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv,
    Nat.reduceSub, Nat.zero_add]
  simp only [bne, Nat.reduceBEq, Bool.not_true, Bool.not_false, Nat.reduceLeDiff, decide_true, decide_false,
    Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.pow_zero,
    Int.reducePow]
  omega

/-! ## The checks for P-384 -/

theorem laneOk_p384_0 : W.laneOk Spec.P384.n 0 = true := by decide +kernel
theorem laneOk_p384_1 : W.laneOk Spec.P384.n 1 = true := by decide +kernel
theorem laneOk_p384_2 : W.laneOk Spec.P384.n 2 = true := by decide +kernel
theorem laneOk_p384_3 : W.laneOk Spec.P384.n 3 = true := by decide +kernel
theorem joinOk_p384_1 : W.joinOk Spec.P384.n (W.Bp 3) (W.Bp 2) = true := by decide +kernel
theorem joinOk_p384_2 : W.joinOk Spec.P384.n W.J1 (W.Bp 1) = true := by decide +kernel
theorem joinOk_p384_3 : W.joinOk Spec.P384.n W.J2 (W.Bp 0) = true := by decide +kernel
theorem wchk_p384_J : (wchk Spec.P384.n W.J1 && wchk Spec.P384.n W.J2) = true := by decide +kernel

theorem combOk_p384 : W.combOk Spec.P384.n = true := by
  have hl : (List.range 4).all (W.laneOk Spec.P384.n) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro k hk
    match k, hk with
    | 0, _ => exact laneOk_p384_0
    | 1, _ => exact laneOk_p384_1
    | 2, _ => exact laneOk_p384_2
    | 3, _ => exact laneOk_p384_3
  simp only [W.combOk, hl, joinOk_p384_1, joinOk_p384_2, joinOk_p384_3, Bool.and_true, Bool.true_and]
  exact wchk_p384_J

/-! ## As points -/

section Points
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree
variable {C : Curve}

/-- What the points' arguments need: `P` on the curve, `2 P = G`, and `G` of odd prime order `n`. -/
structure Half (C : Curve) (P : Point C) : Prop where
  law : Law C
  onP : onCurve C P = true
  dbl : Spec.Weierstrass.add P P = G C
  ordG : mul C.n (G C) = .infinity
  pos : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1

theorem Half.dvd {P : Point C} (h : Half C P) {a b : Int} (e : zmul a P = zmul b P) : (C.n : Int) ∣ a - b :=
  h.law.zmul_dvd_half h.onP h.dbl h.ordG h.pos h.cop e

theorem zmul_zero (P : Point C) : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]

/-- A multiple that is not one of `n` has a nonzero ordinate. -/
theorem Half.afy_ne {P : Point C} (h : Half C P) {a : Int} (ha : ¬ (C.n : Int) ∣ a) : afy (zmul a P) ≠ 0 := by
  intro hy
  have hc := h.law.onCurve_zmul h.onP a
  generalize hQ : zmul a P = Q at hy hc
  cases Q with
  | infinity => exact ha (by simpa using h.dvd (hQ.trans (zmul_zero P).symm))
  | affine x y =>
    obtain rfl : y = 0 := hy
    have e : zmul (-a) P = zmul a P := by
      rw [zmul_neg, hQ]; show Point.affine x (-0) = _; rw [Lean.Grind.AddCommGroup.neg_zero]
    have d := h.dvd e
    refine ha (dvd_of_dvd_two_pow h.odd 1 ?_)
    obtain ⟨x, hx⟩ := d
    exact ⟨-x, by rw [Int.mul_neg, ← hx]; grind⟩

/-- Multiples of distinct abscissas: neither, their difference nor their sum a multiple of `n`. -/
theorem Half.afx_ne {P : Point C} (h : Half C P) {a b : Int} (ha : ¬ (C.n : Int) ∣ a) (hb : ¬ (C.n : Int) ∣ b)
    (hd : ¬ (C.n : Int) ∣ a - b) (hs : ¬ (C.n : Int) ∣ a + b) : afx (zmul a P) ≠ afx (zmul b P) := by
  intro hx
  have hca := h.law.onCurve_zmul h.onP a
  have hcb := h.law.onCurve_zmul h.onP b
  generalize hA : zmul a P = A at hx hca
  generalize hB : zmul b P = B' at hx hcb
  cases A with
  | infinity => exact ha (by simpa using h.dvd (hA.trans (zmul_zero P).symm))
  | affine x y =>
    cases B' with
    | infinity => exact hb (by simpa using h.dvd (hB.trans (zmul_zero P).symm))
    | affine x' y' =>
      obtain rfl : x = x' := hx
      have e : y' = y ∨ y' = -y := by
        simp only [onCurve, decide_eq_true_eq] at hca hcb
        by_contra hne
        have h1 : y' - y ≠ 0 := fun h0 => hne (.inl (by grind))
        have h2 : y' + y ≠ 0 := fun h0 => hne (.inr (by grind))
        exact h.law.mul_ne_zero h1 h2 (by grind)
      rcases e with e | e
      · subst e; exact hd (h.dvd (hA.trans hB.symm))
      · have : zmul a P = zmul (-b) P := by
          rw [zmul_neg, hA, hB, e]; show _ = Point.affine x (- -y); rw [Lean.Grind.AddCommGroup.neg_neg]
        have := h.dvd this
        exact hs (by rwa [Int.sub_neg] at this)

theorem Half.nadd {P : Point C} (h : Half C P) (a b : Int) :
    negPt (Spec.Weierstrass.add (zmul a P) (zmul b P)) = zmul (-(a + b)) P := by
  rw [h.law.add_zmul h.onP, zmul_neg]

/-- The multiple of `−(a + b)`'s terms. -/
theorem Half.naddW {P : Point C} (h : Half C P) (B : Nat) {X Y : Point C} {a b : List (Nat × Nat × Int)}
    (hX : X = zmul (wsum B a) P) (hY : Y = zmul (wsum B b) P) :
    negPt (Spec.Weierstrass.add X Y) = zmul (wsum B (W.nadd a b)) P := by
  rw [hX, hY, h.nadd, W.nadd, wsum_neg, wsum_append]

theorem Half.pairW {P : Point C} (h : Half C P) {a b : List (Nat × Nat × Int)} (hab : W.pairOk C.n a b = true)
    (B : Nat) : afx (zmul (wsum B a) P) ≠ afx (zmul (wsum B b) P) := by
  simp only [W.pairOk, Bool.and_eq_true] at hab
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hab
  refine h.afx_ne (wchk_ok h.odd h1 B) (wchk_ok h.odd h2 B) ?_ ?_
  · have := wchk_ok h.odd h3 B; rwa [wsum_append, wsum_neg, ← Int.sub_eq_add_neg] at this
  · have := wchk_ok h.odd h4 B; rwa [wsum_append] at this

theorem Half.dblW {P : Point C} (h : Half C P) (B : Nat) (r : List (Nat × Nat × Int)) :
    Spec.Weierstrass.add (zmul (wsum B r) P) (zmul (wsum B r) P) = zmul (wsum B (wdbl r)) P := by
  rw [h.law.add_zmul h.onP, wsum_dbl B r]; congr 1; omega_using []

theorem Half.joinW {P : Point C} (h : Half C P) (B : Nat) {R T : Point C} {r t : List (Nat × Nat × Int)}
    (hR : R = zmul (wsum B r) P) (hT : T = zmul (wsum B t) P) : joinPt R T = zmul (wsum B (W.join r t)) P := by
  rw [joinPt, hR, hT, h.dblW, h.law.add_zmul h.onP, h.law.add_zmul h.onP, ← zmul_neg, W.join, wsum_neg,
    wsum_append, wsum_dbl B (wdbl r), wsum_dbl B r]
  congr 1; omega_using []

/-- A join meets no exceptional case, for the checks and a result that is not a multiple of `n`. -/
theorem Half.joinOk {P : Point C} (h : Half C P) (B : Nat) {R T : Point C} {r t : List (Nat × Nat × Int)}
    (hR : R = zmul (wsum B r) P) (hT : T = zmul (wsum B t) P) (hj : W.joinOk C.n r t = true)
    (hJ : ¬ (C.n : Int) ∣ wsum B (W.join r t)) : JoinOk R T := by
  simp only [W.joinOk, Bool.and_eq_true] at hj
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  have hp := h2
  simp only [W.pairOk, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨p1, p2⟩, -⟩, -⟩ := hp
  subst hR hT
  refine ⟨h.afy_ne (wchk_ok h.odd h1 B), ?_, ?_⟩
  · rw [h.dblW]; exact h.pairW h2 B
  · rw [h.dblW, h.law.add_zmul h.onP, ← wsum_append]
    refine h.afx_ne (wchk_ok h.odd h3 B) (wchk_ok h.odd p1 B) ?_ ?_
    · rw [wsum_append]; have := wchk_ok h.odd p2 B; rwa [show ∀ x y : Int, x + y - x = y from fun _ _ => by omega_using []]
    · rw [W.join, wsum_neg, wsum_append, wsum_dbl B (wdbl r)] at hJ
      rw [wsum_append]; intro hd; exact hJ ((Int.dvd_neg).mpr (by
        rwa [show ∀ x y : Int, x + y + x = 2 * x + y from fun _ _ => by omega_using []] at hd))

section Tree
variable {P : Point C} (h : Half C P) (B : Nat) {E₀ : Nat → Nat → Fe C}
  (hT : ∀ k < 4, ∀ i < 16, CVP.T E₀ k i = zmul (wsum B (W.leaf k i)) P)
include h hT

theorem S1_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 4) : CVP.S1 E₀ k j = zmul (wsum B (W.S1 k j)) P :=
  h.naddW B (hT k hk _ (by omega)) (hT k hk _ (by omega))

theorem S2_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 2) : CVP.S2 E₀ k j = zmul (wsum B (W.S2 k j)) P :=
  h.naddW B (S1_pt h B hT hk (by omega)) (S1_pt h B hT hk (by omega))

theorem R1_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 4) : CVP.R1 E₀ k j = zmul (wsum B (W.R1 k j)) P :=
  h.naddW B (hT k hk _ (by omega)) (hT k hk _ (by omega))

theorem A_pt {k : Nat} (hk : k < 4) : CVP.A E₀ k = zmul (wsum B (W.A k)) P :=
  h.naddW B (S2_pt h B hT hk (by omega)) (S2_pt h B hT hk (by omega))

theorem UV_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 2) : CVP.UV E₀ k j = zmul (wsum B (W.UV k j)) P :=
  h.naddW B (R1_pt h B hT hk (by omega)) (R1_pt h B hT hk (by omega))

theorem LL_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 2) : CVP.LL E₀ k j = zmul (wsum B (W.LL k j)) P :=
  h.naddW B (A_pt h B hT hk) (UV_pt h B hT hk hj)

theorem Bp_pt {k : Nat} (hk : k < 4) : CVP.Bp E₀ k = zmul (wsum B (W.Bp k)) P :=
  h.naddW B (LL_pt h B hT hk (by omega)) (LL_pt h B hT hk (by omega))

/-- A lane's chords meet no exceptional case. -/
theorem laneOk_pts {k : Nat} (hk : k < 4) (hl : W.laneOk C.n k = true) : LaneOk E₀ k := by
  simp only [W.laneOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨h14, h12⟩, h4⟩, h7⟩ := hl
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · show afx (CVP.T E₀ k (8 + 2 * j + 0)) ≠ afx (CVP.T E₀ k (8 + 2 * j + 1))
    rw [hT k hk _ (by omega), hT k hk _ (by omega)]; exact h.pairW (h14 j hj).1 B
  · rw [S1_pt h B hT hk (by omega), S1_pt h B hT hk (by omega)]; exact h.pairW (h12 j hj).1.1 B
  · show afx (CVP.T E₀ k (0 + 2 * j + 0)) ≠ afx (CVP.T E₀ k (0 + 2 * j + 1))
    rw [hT k hk _ (by omega), hT k hk _ (by omega)]; exact h.pairW (h14 j hj).2 B
  · rw [S2_pt h B hT hk (by omega), S2_pt h B hT hk (by omega)]; exact h.pairW h4 B
  · rw [R1_pt h B hT hk (by omega), R1_pt h B hT hk (by omega)]; exact h.pairW (h12 j hj).1.2 B
  · rw [A_pt h B hT hk, UV_pt h B hT hk hj]; exact h.pairW (h12 j hj).2 B
  · rw [LL_pt h B hT hk (by omega), LL_pt h B hT hk (by omega)]; exact h.pairW h7 B

theorem J3_pt : CVP.J1 E₀ = zmul (wsum B W.J1) P ∧ CVP.J2 E₀ = zmul (wsum B W.J2) P ∧
    CVP.J3 E₀ = zmul (wsum B W.J3) P := by
  have j1 : CVP.J1 E₀ = zmul (wsum B W.J1) P := h.joinW B (Bp_pt h B hT (by decide)) (Bp_pt h B hT (by decide))
  have j2 : CVP.J2 E₀ = zmul (wsum B W.J2) P := h.joinW B j1 (Bp_pt h B hT (by decide))
  exact ⟨j1, j2, h.joinW B j2 (Bp_pt h B hT (by decide))⟩

end Tree

/-- The scalar of the comb's terms: `2 k − n` for `B = k + (2^384 − 1 − n) / 2`. -/
theorem hHi_384 {n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ 384) (hodd : n % 2 = 1) :
    hHi (k + (2 ^ 384 - 1 - n) / 2) 6 8 8 0 = 2 * (k : Int) - n := by
  rw [hHi_zero]
  have hB : k + (2 ^ 384 - 1 - n) / 2 < 2 ^ (8 * 6 * 8) := by
    rw [show 8 * 6 * 8 = 384 by rfl]; omega_using [hk, hN, hodd]
  rw [Nat.mod_eq_of_lt hB, show 8 * 6 * 8 = 384 by rfl]
  have e0 : 2 * (k + (2 ^ 384 - 1 - n) / 2) + 1 + n = 2 * k + 2 ^ 384 := by omega_using [hk, hN, hodd]
  generalize k + (2 ^ 384 - 1 - n) / 2 = B at e0 ⊢
  have := congrArg (fun x : Nat => (x : Int)) e0
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
  omega_using [this]

/-- The comb's result, from leaves that are the signed digits of `B = k + (2^384 − 1 − n) / 2` times `P = G / 2`:
`[k]G` in projective coordinates, for `0 < k < n`. -/
theorem comb_result {P : Point C} (h : Half C P) (hordP : mul C.n P = .infinity)
    (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (hN : C.n ≤ 2 ^ 384) (hchk : W.combOk C.n = true)
    {k : Nat} (hk0 : 0 < k) (hk : k < C.n) {E₀ : Nat → Nat → Fe C}
    (hT : ∀ l < 4, ∀ i < 16, CVP.T E₀ l i = zmul (wsum (k + (2 ^ 384 - 1 - C.n) / 2) (W.leaf l i)) P) :
    ∃ W : Fe C, W ≠ 0 ∧ CV.fin E₀ = [afx (mul k (G C)) * W, afy (mul k (G C)) * W, W] ∧
      mul k (G C) = .affine (afx (mul k (G C))) (afy (mul k (G C))) := by
  have hfin : zmul (2 * (k : Int) - C.n) P = mul k (G C) := by
    have hf0 := hamb_final (N := 384) h.law h.onP h.dbl hordP hk hN (by decide) h.odd
    have e := hHi_zero (k + (2 ^ 384 - 1 - C.n) / 2) 6 8 8
    rw [hHi_384 hk hN h.odd, show 8 * 6 * 8 = 384 from rfl] at e
    rwa [← e] at hf0
  generalize hB : k + (2 ^ 384 - 1 - C.n) / 2 = B at hT
  have hc := hchk
  simp only [W.combOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hl, hj1⟩, hj2⟩, hj3⟩, hJ1⟩, hJ2⟩ := hc
  obtain ⟨e1, e2, e3⟩ := J3_pt h B hT
  have hv : wsum B W.J3 = 2 * (k : Int) - C.n := by rw [wsum_J3, ← hB, hHi_384 hk hN h.odd]
  have hR : CVP.J3 E₀ = mul k (G C) := by
    rw [e3, hv, hfin]
  have hJ3 : ¬ (C.n : Int) ∣ wsum B W.J3 := by
    rw [hv]; exact not_dvd_of_odd (by omega_using [h.odd]) (by omega_using [hk0]) (by omega_using [hk])
  obtain ⟨W, hW, hf, ha'⟩ := comb_pts h.law ha h2 E₀ (fun l hl' => laneOk_pts h B hT hl' (hl l hl'))
    (h.joinOk B (Bp_pt h B hT (by decide)) (Bp_pt h B hT (by decide)) hj1 (wchk_ok h.odd hJ1 B))
    (h.joinOk B e1 (Bp_pt h B hT (by decide)) hj2 (wchk_ok h.odd hJ2 B))
    (h.joinOk B e2 (Bp_pt h B hT (by decide)) hj3 hJ3)
  rw [hR] at hf ha'
  exact ⟨W, hW, hf, ha'⟩

end Points

end VG.Proof.Fe48.X86_64.P384Digits
