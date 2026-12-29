module

public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.Tree
import VerifiedGarbage.Proof.Framework.Omega
import Batteries.Tactic.Init

/-!
# Multiples of a point as signed sums of a scalar's bits

A comb's points are multiples of `P` that are signed sums of the scalar's digits: `wsum B l`, for a list `l` of
terms `(b, e, c)`, each `c ε_b 2^e` with `ε_b = ±1` the sign of bit `b` of `B`. A chord's two points have distinct
abscissas when neither multiple, nor their sum or difference, is a multiple of `n`, and `wchk` checks that of a list
of terms whatever the scalar: its lowest power of two has an odd coefficient, and the sum of every term's magnitude
is below `n` times that power; or its highest power is one bit's and outweighs the rest.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.Terms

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

/-- The sum of every coefficient. -/
def wcoefAll : List (Nat × Nat × Int) → Int
  | [] => 0
  | (_, _, c) :: l => c + wcoefAll l

/-- The lowest power of two of the terms. (`min a b` is `a - (a - b)`, in functions of `Nat` that the kernel
computes with: it would evaluate the rest of the list twice for `min`, at every term.) -/
def wmin : List (Nat × Nat × Int) → Nat
  | [] => 0
  | [(_, e, _)] => e
  | (_, e, _) :: l => Nat.sub e (Nat.sub e (wmin l))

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

/-- The highest power of two of the terms, as `wmin`. -/
def wmax : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (_, e, _) :: l => Nat.add (Nat.sub e (wmax l)) (wmax l)

/-- The bit of the first term of `2^P`. -/
def wbitAt (P : Nat) : List (Nat × Nat × Int) → Nat
  | [] => 0
  | (b, e, _) :: l => bif e == P then b else wbitAt P l

/-- `k n`. The kernel evaluates `n` first, once: a check that uses it at every term would evaluate it there. -/
def forceN {β : Type} (n : Nat) (k : Nat → β) : β := Nat.casesOn (motive := fun _ => β) (Nat.succ n) (k n) k

theorem forceN_eq {β : Type} (n : Nat) (k : Nat → β) : forceN n k = k n := rfl

/-- `k c`, as `forceN`. -/
def forceI {β : Type} (c : Int) (k : Int → β) : β :=
  Int.casesOn (motive := fun _ => β) c (fun n => forceN n fun n => k (.ofNat n)) (fun n => forceN n fun n => k (.negSucc n))

theorem forceI_eq {β : Type} (c : Int) (k : Int → β) : forceI c k = k c := by cases c <;> rfl

/-- `k l`, as `forceN`: the list written out, not the sums and differences it is made of. -/
noncomputable def forceW {β : Type} (l : List (Nat × Nat × Int)) : (List (Nat × Nat × Int) → β) → β :=
  List.rec (motive := fun _ => (List (Nat × Nat × Int) → β) → β) (fun k => k [])
    (fun x _ r k => forceN x.1 fun b => forceN x.2.1 fun e => forceI x.2.2 fun c => r fun l => k ((b, e, c) :: l)) l

theorem forceW_eq {β : Type} (l : List (Nat × Nat × Int)) (k : List (Nat × Nat × Int) → β) : forceW l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => exact (forceI_eq x.2.2 fun c => forceW l fun l => k ((x.1, x.2.1, c) :: l)).trans (ih _)

/-- Either check. -/
def wchk (n : Nat) (l : List (Nat × Nat × Int)) : Bool :=
  (forceN (wmin l) fun p => wchkAt n p l) || forceN (wmax l) fun P => forceN (wbitAt P l) fun b => wtopAt n P b l

theorem wchk_ok {n : Nat} {l : List (Nat × Nat × Int)} (hn : n % 2 = 1) (h : wchk n l = true) (B : Nat) :
    ¬ (n : Int) ∣ wsum B l := by
  simp only [wchk, forceN_eq, Bool.or_eq_true] at h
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


theorem wsum_range (B : Nat) (f g : Nat → Nat) (c : Int) : ∀ t,
    wsum B ((List.range t).map fun j => (f j, g j, c)) = c * isum (fun j => hEps B (f j) * 2 ^ (g j)) t
  | 0 => by simp [wsum, isum]
  | t + 1 => by
    rw [List.range_succ, List.map_append, wsum_append, wsum_range B f g c t, isum]
    simp only [List.map_cons, List.map_nil, wsum]; grind

/-- `−(a + b)`. -/
def nadd (a b : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := wneg (a ++ b)

/-! ## Terms merged, and a top of several bits -/

/-- The term `t` added to `l`: to the term of the same bit and power, if there is one. -/
def wadd (t : Nat × Nat × Int) : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => [t]
  | u :: l => bif u.1 == t.1 && u.2.1 == t.2.1 then (u.1, u.2.1, u.2.2 + t.2.2) :: l else u :: wadd t l

/-- The terms with those of the same bit and power merged, and zero terms left out. -/
def wnorm (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := (l.foldr wadd []).filter fun x => x.2.2 != 0

theorem wsum_wadd (B : Nat) (t : Nat × Nat × Int) : ∀ l, wsum B (wadd t l) = wsum B (t :: l)
  | [] => rfl
  | (b, e, c) :: l => by
    obtain ⟨b', e', c'⟩ := t
    simp only [wadd]
    by_cases h : (b == b' && e == e') = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [beq_self_eq_true, Bool.and_self, Bool.cond_true, wsum]; grind
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.cond_false, wsum, wsum_wadd B (b', e', c') l]; grind

theorem wsum_filter0 (B : Nat) : ∀ l : List (Nat × Nat × Int), wsum B (l.filter fun x => x.2.2 != 0) = wsum B l
  | [] => rfl
  | (b, e, c) :: l => by
    simp only [List.filter_cons]
    by_cases h : c = 0
    · subst h; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, wsum, wsum_filter0 B l]; grind
    · simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte, wsum, wsum_filter0 B l]

theorem wsum_wnorm (B : Nat) (l : List (Nat × Nat × Int)) : wsum B (wnorm l) = wsum B l := by
  rw [wnorm, wsum_filter0]
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.foldr_cons, wsum_wadd]; obtain ⟨b, e, c⟩ := t; simp only [wsum, ih]

/-- The terms of `2^P`. -/
def wat (P : Nat) (l : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := l.filter fun x => x.2.1 == P

/-- The signed sum of the coefficients. -/
def wsig (B : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (b, _, c) :: l => c * hEps B b + wsig B l

theorem wsum_split (B P : Nat) : ∀ l : List (Nat × Nat × Int), l.all (fun x => x.2.1 ≤ P) = true →
    wsum B l = wsig B (wat P l) * 2 ^ P + wsum B (wbelow P l)
  | [] => fun _ => by simp [wsum, wsig, wat, wbelow]
  | (b, e, c) :: l => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := wsum_split B P l h.2
    simp only [wsum, wat, wbelow, List.filter_cons]
    by_cases he : e = P
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.false_eq_true, wsig]
      rw [ih, wat, wbelow]; grind
    · have hlt : e < P := by omega_using [h.1, he]
      simp only [beq_iff_eq, he, ↓reduceIte, hlt, decide_true, wsum]
      rw [ih, wat, wbelow]; grind

/-- The signed sum of the coefficients has the parity of their sum. -/
theorem wsig_mod2 (B : Nat) : ∀ l : List (Nat × Nat × Int), (wsig B l - wcoefAll l) % 2 = 0
  | [] => by simp [wsig, wcoefAll]
  | (b, _, c) :: l => by
    have ih := wsig_mod2 B l
    simp only [wsig, wcoefAll]
    unfold hEps; split <;> omega_using [ih]

/-- `wsum B l` is never a multiple of `n`: all terms at most `2^P`, the coefficients of `2^P` of odd sum, the terms
below it smaller than `2^P` in all, and magnitudes below `n`. -/
def wtopOdd (n P : Nat) (l : List (Nat × Nat × Int)) : Bool :=
  l.all (fun x => x.2.1 ≤ P) && wcoefAll (wat P l) % 2 == 1 && decide (wabs (wbelow P l) < 2 ^ P) &&
    decide (wabs l < n)

theorem wtopOdd_ok {n P : Nat} {l : List (Nat × Nat × Int)} (h : wtopOdd n P l = true) (B : Nat) :
    ¬ (n : Int) ∣ wsum B l := by
  simp only [wtopOdd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hall, hodd⟩, hdom⟩, hlt⟩ := h
  have hv := wsum_split B P l hall
  have hb := wsum_bound B (wbelow P l)
  have hb' := wsum_bound B l
  have hm := wsig_mod2 B (wat P l)
  have hs : wsig B (wat P l) ≠ 0 := fun h0 => by omega_using [hm, hodd, h0]
  have hp : (0 : Int) < 2 ^ P := Int.pow_pos (by decide)
  have hdom' : (wabs (wbelow P l) : Int) < 2 ^ P := by
    have := Int.ofNat_lt.mpr hdom; rwa [Int.natCast_pow] at this
  have hne : wsum B l ≠ 0 := by
    rw [hv]
    generalize wsig B (wat P l) = s at hs
    generalize (2 : Int) ^ P = Q at hp hdom'
    rcases Int.lt_trichotomy s 0 with h | h | h
    · have : s * Q ≤ -Q := by
        have := Int.mul_le_mul_of_nonneg_right (show s ≤ -1 by omega_using [h]) (Int.le_of_lt hp)
        omega_using [this]
      omega_using [this, hb.2, hdom']
    · exact absurd h hs
    · have : Q ≤ s * Q := by
        have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ s by omega_using [h]) (Int.le_of_lt hp)
        omega_using [this]
      omega_using [this, hb.1, hdom']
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

/-- Any check, on the terms merged. -/
noncomputable def wchkN (n : Nat) (l : List (Nat × Nat × Int)) : Bool :=
  wchk n l || (forceN (wmax l) fun P => wtopOdd n P l) ||
    forceW (wnorm l) fun l => wchk n l || forceN (wmax l) fun P => wtopOdd n P l

theorem wchkN_ok {n : Nat} {l : List (Nat × Nat × Int)} (hn : n % 2 = 1) (h : wchkN n l = true) (B : Nat) :
    ¬ (n : Int) ∣ wsum B l := by
  simp only [wchkN, forceN_eq, forceW_eq, Bool.or_eq_true] at h
  rcases h with (h | h) | h | h
  · exact wchk_ok hn h B
  · exact wtopOdd_ok h B
  · rw [← wsum_wnorm]; exact wchk_ok hn h B
  · rw [← wsum_wnorm]; exact wtopOdd_ok h B

/-- `pairOk` with the merged checks. -/
noncomputable def pairOkN (n : Nat) (a b : List (Nat × Nat × Int)) : Bool :=
  forceW a fun a => forceW b fun b => wchkN n a && wchkN n b && wchkN n (a ++ wneg b) && wchkN n (a ++ b)

/-- Two points of distinct abscissas: neither multiple, their difference nor their sum a multiple of `n`. -/
noncomputable def pairOk (n : Nat) (a b : List (Nat × Nat × Int)) : Bool :=
  forceW a fun a => forceW b fun b => wchk n a && wchk n b && wchk n (a ++ wneg b) && wchk n (a ++ b)

section Points
open Spec.Weierstrass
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


theorem Half.pairW {P : Point C} (h : Half C P) {a b : List (Nat × Nat × Int)} (hab : pairOk C.n a b = true)
    (B : Nat) : afx (zmul (wsum B a) P) ≠ afx (zmul (wsum B b) P) := by
  simp only [pairOk, forceW_eq, Bool.and_eq_true] at hab
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hab
  refine h.afx_ne (wchk_ok h.odd h1 B) (wchk_ok h.odd h2 B) ?_ ?_
  · have := wchk_ok h.odd h3 B; rwa [wsum_append, wsum_neg, ← Int.sub_eq_add_neg] at this
  · have := wchk_ok h.odd h4 B; rwa [wsum_append] at this

theorem Half.pairWN {P : Point C} (h : Half C P) {a b : List (Nat × Nat × Int)} (hab : pairOkN C.n a b = true)
    (B : Nat) : afx (zmul (wsum B a) P) ≠ afx (zmul (wsum B b) P) := by
  simp only [pairOkN, forceW_eq, Bool.and_eq_true] at hab
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hab
  refine h.afx_ne (wchkN_ok h.odd h1 B) (wchkN_ok h.odd h2 B) ?_ ?_
  · have := wchkN_ok h.odd h3 B; rwa [wsum_append, wsum_neg, ← Int.sub_eq_add_neg] at this
  · have := wchkN_ok h.odd h4 B; rwa [wsum_append] at this

/-- The multiple of `−(a + b)`'s terms. -/
theorem Half.naddW {P : Point C} (h : Half C P) (B : Nat) {X Y : Point C} {a b : List (Nat × Nat × Int)}
    (hX : X = zmul (wsum B a) P) (hY : Y = zmul (wsum B b) P) :
    negPt (Spec.Weierstrass.add X Y) = zmul (wsum B (Terms.nadd a b)) P := by
  rw [hX, hY, h.nadd, Terms.nadd, wsum_neg, wsum_append]

theorem Half.dblW {P : Point C} (h : Half C P) (B : Nat) (r : List (Nat × Nat × Int)) :
    Spec.Weierstrass.add (zmul (wsum B r) P) (zmul (wsum B r) P) = zmul (wsum B (wdbl r)) P := by
  rw [h.law.add_zmul h.onP, wsum_dbl B r]; congr 1; omega_using []

end Points

end VG.Proof.Weierstrass.Terms
