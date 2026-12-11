module

public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The signed comb, on any target

Hamburg's comb ("Fast and compact elliptic-curve cryptography", 2012) reads
`N = nc t s` bits of `B` as `nc` combs of `t` teeth `s` bits apart, in `s`
rounds: in round `i`, comb `c`'s tooth `j` is bit `(c t + j) s + i`. Each bit
is a sign, `ε_p = ±1` (`hEps`), so that `Σ_{p<N} ε_p 2^p = 2 B + 1 - 2^N`
(`isum_eps`, for `B < 2^N`), and comb `c`'s digit in round `i`,
`Σ_{j<t} ε_{(ct+j)s+i} 2^((ct+j)s)` (`hDig`), is one of `2^t` odd multiples of
`2^(cts)`, which come in pairs of opposites: its top tooth's sign times the
entry `hVal t s c m` of a table of `2^(t-1)`, `m` the other teeth, or their
complement for a negative top tooth (`hIdx`, `hDig_eq`).

The comb adds the digits of round `s - 1` first, doubling between rounds
(Horner's rule): before round `i`, with `r = i + 1` rounds left, its
accumulator is twice `hHi r`, the rounds above (`hHi_step`), and after the
last, `hHi 0`, which is `Σ_{p<N} ε_p 2^p` (`hHi_zero`). Its points are
multiples of a point `P` with `2 P = G` (`HambOk.dbl`), so that for
`B = k + (2^N - 1 - n) / 2` the result is `[2 k - n]P = [k]G`
(`hamb_final`, for `[n]P = O`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

/-! ## Sums -/

/-- `Σ_{x<k} f x`. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => isum f k + f k

theorem isum_congr {f g : Nat → Int} : ∀ {k : Nat}, (∀ x < k, f x = g x) → isum f k = isum g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [isum, isum, isum_congr (fun x hx => h x (by omega_using [hx])), h k (by omega_using [])]

theorem isum_zero_fn (k : Nat) : isum (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [isum, ih]; rfl

theorem isum_add_len (f : Nat → Int) (a : Nat) : ∀ b, isum f (a + b) = isum f a + isum (fun x => f (a + x)) b
  | 0 => by simp [isum]
  | b + 1 => by
    rw [← Nat.add_assoc, isum, isum_add_len f a b, isum]
    omega_using []

theorem isum_succ' (f : Nat → Int) (k : Nat) : isum f (k + 1) = f 0 + isum (fun x => f (x + 1)) k := by
  rw [Nat.add_comm, isum_add_len]
  simp only [isum, Int.zero_add]
  exact congrArg _ (isum_congr fun x _ => by rw [Nat.add_comm])

theorem isum_add_fn (f g : Nat → Int) : ∀ k, isum (fun x => f x + g x) k = isum f k + isum g k
  | 0 => rfl
  | k + 1 => by rw [isum, isum, isum, isum_add_fn f g k]; omega_using []

theorem isum_mul_left (c : Int) (f : Nat → Int) : ∀ k, isum (fun x => c * f x) k = c * isum f k
  | 0 => by simp [isum]
  | k + 1 => by rw [isum, isum, isum_mul_left c f k, Int.mul_add]

theorem isum_block (f : Nat → Int) (b : Nat) :
    ∀ a, isum f (a * b) = isum (fun q => isum (fun r => f (q * b + r)) b) a
  | 0 => by simp [isum]
  | a + 1 => by rw [Nat.succ_mul, isum_add_len, isum_block f b a, isum]

theorem isum_swap (g : Nat → Nat → Int) (b : Nat) :
    ∀ a, isum (fun x => isum (fun y => g x y) b) a = isum (fun y => isum (fun x => g x y) a) b
  | 0 => by simp only [isum]; exact (isum_zero_fn b).symm
  | a + 1 => by
    rw [isum, isum_swap g b a, ← isum_add_fn]
    rfl

/-! ## Signs -/

/-- The sign of bit `p` of `B`: `1` if it is set, else `-1`. -/
def hEps (B p : Nat) : Int := if B.testBit p then 1 else -1

/-- `Σ_{p<N} ε_p 2^p = 2 (B mod 2^N) + 1 - 2^N`. -/
theorem isum_eps (B : Nat) : ∀ N, isum (fun p => hEps B p * 2 ^ p) N = 2 * ((B % 2 ^ N : Nat) : Int) + 1 - 2 ^ N
  | 0 => by simp [isum, Nat.mod_one]
  | N + 1 => by
    rw [isum, isum_eps B N, Nat.mod_pow_succ, hEps, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (B / 2 ^ N) with h | h <;> simp [h, Int.pow_succ] <;> omega_using []

/-! ## Horner's rule with a stride -/

/-- `Σ_{j<k} v (d + j s) 2^j`, from the top. -/
def hornerS (v : Nat → Nat) (s : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | d, k + 1 => 2 * hornerS v s (d + s) k + v d

/-- Bit `p` of `B`, as a number. -/
def hBitN (B p : Nat) : Nat := (B.testBit p).toNat

theorem hBitN_le (B p : Nat) : hBitN B p ≤ 1 := Bool.toNat_le _

theorem hornerS_lt {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (s : Nat) : ∀ d k, hornerS v s d k < 2 ^ k
  | _, 0 => Nat.one_pos
  | d, k + 1 => by
    have := hornerS_lt hv s (d + s) k
    have := hv d
    simp only [hornerS, Nat.pow_succ]; omega_arith

theorem hornerS_congr {v v' : Nat → Nat} {st : Nat} : ∀ {d d' k : Nat},
    (∀ j < k, v (d + j * st) = v' (d' + j * st)) → hornerS v st d k = hornerS v' st d' k
  | _, _, 0, _ => rfl
  | d, d', k + 1, h => by
    simp only [hornerS]
    rw [hornerS_congr (d := d + st) (d' := d' + st) (k := k) fun j hj => by
      rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_arith,
        show d' + st + j * st = d' + (j + 1) * st by rw [Nat.succ_mul]; omega_arith]
      exact h (j + 1) (by omega_arith)]
    have := h 0 (by omega_arith)
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at this
    rw [this]

theorem mul3 (c w s : Nat) : c * w * s = w * s * c := by
  rw [Nat.mul_comm c w, Nat.mul_assoc, Nat.mul_comm c s, ← Nat.mul_assoc]

/-! ## The teeth's values -/

/-- `Σ_{j<k} (2 m_j - 1) 2^(js)`, for the bits `m_j` of `m`. -/
def hSv (s : Nat) : Nat → Nat → Int
  | _, 0 => 0
  | m, k + 1 => (2 * ((m % 2 : Nat) : Int) - 1) + 2 ^ s * hSv s (m / 2) k

/-- The signs of the teeth from `d`, `s` apart, are those of the bits of their
number by Horner's rule. -/
theorem isum_teeth (B s : Nat) : ∀ k d, isum (fun j => hEps B (d + j * s) * 2 ^ (j * s)) k =
    hSv s (hornerS (hBitN B) s d k) k
  | 0, _ => rfl
  | k + 1, d => by
    rw [isum_succ']
    have e : ∀ x, hEps B (d + (x + 1) * s) * 2 ^ ((x + 1) * s) =
        2 ^ s * (hEps B (d + s + x * s) * 2 ^ (x * s)) := fun x => by
      rw [show d + (x + 1) * s = d + s + x * s by rw [Nat.succ_mul]; omega_using [],
        show (x + 1) * s = s + x * s by rw [Nat.succ_mul]; omega_using [], Int.pow_add]
      grind
    rw [isum_congr (fun x _ => e x), isum_mul_left, isum_teeth B s k (d + s)]
    simp only [hSv, hornerS]
    have hb := hBitN_le B d
    have h2 : (2 * hornerS (hBitN B) s (d + s) k + hBitN B d) % 2 = hBitN B d := by omega_using [hb]
    have h3 : (2 * hornerS (hBitN B) s (d + s) k + hBitN B d) / 2 = hornerS (hBitN B) s (d + s) k := by
      omega_using [hb]
    rw [h2, h3]
    congr 1
    rw [Nat.zero_mul, Nat.add_zero, hEps, hBitN]
    cases B.testBit d <;> rfl

/-- The complement of `x` in `k` bits has the opposite signs. -/
theorem hSv_compl (s : Nat) : ∀ k x, x < 2 ^ k → hSv s (2 ^ k - 1 - x) k = -hSv s x k
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    simp only [hSv]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : x / 2 < 2 ^ k := by omega_using [hp, hx]
    have e1 : (2 ^ (k + 1) - 1 - x) / 2 = 2 ^ k - 1 - x / 2 := by omega_using [hp, hx]
    have e2 : ((2 ^ (k + 1) - 1 - x) % 2 : Nat) = 1 - x % 2 := by omega_using [hp, hx]
    rw [e1, e2, hSv_compl s k (x / 2) hq]
    have : x % 2 ≤ 1 := by omega_using []
    rw [Int.mul_neg]
    rw [show ((1 - x % 2 : Nat) : Int) = 1 - ((x % 2 : Nat) : Int) by omega_using [this]]
    omega_using []

/-- Entry `m` of comb `c`'s table: `2^(cts) (2^((t-1)s) + Σ_{j<t-1} (2 m_j - 1) 2^(js))`. -/
def hVal (t s c m : Nat) : Int := 2 ^ (c * t * s) * (2 ^ ((t - 1) * s) + hSv s m (t - 1))

/-- The low teeth of comb `c` in round `i`, by Horner's rule. -/
def hLow (B t s c i : Nat) : Nat := hornerS (hBitN B) s (c * t * s + i) (t - 1)

/-- The top tooth of comb `c` in round `i`. -/
def hTop (B t s c i : Nat) : Bool := B.testBit (c * t * s + i + (t - 1) * s)

/-- The entry of comb `c` in round `i`: the low teeth, or their complement for
a clear top tooth. -/
def hIdx (B t s c i : Nat) : Nat :=
  if hTop B t s c i then hLow B t s c i else 2 ^ (t - 1) - 1 - hLow B t s c i

theorem hLow_lt (B t s c i : Nat) : hLow B t s c i < 2 ^ (t - 1) := hornerS_lt (hBitN_le B) s _ _

theorem hIdx_lt (B t s c i : Nat) : hIdx B t s c i < 2 ^ (t - 1) := by
  have := hLow_lt B t s c i
  have := Nat.two_pow_pos (t - 1)
  unfold hIdx; split <;> omega_arith

/-- Comb `c`'s digit in round `i`: `Σ_{j<t} ε_{(ct+j)s+i} 2^((ct+j)s)`. -/
def hDig (B t s c i : Nat) : Int :=
  isum (fun j => hEps B ((c * t + j) * s + i) * 2 ^ ((c * t + j) * s)) t

/-- The digit is the entry of its index, negated for a clear top tooth. -/
theorem hDig_eq {t : Nat} (ht : 1 ≤ t) (B s c i : Nat) :
    hDig B t s c i = (if hTop B t s c i then 1 else -1) * hVal t s c (hIdx B t s c i) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega_using [ht]⟩
  have e : ∀ j, hEps B ((c * (t + 1) + j) * s + i) * 2 ^ ((c * (t + 1) + j) * s) =
      2 ^ (c * (t + 1) * s) * (hEps B (c * (t + 1) * s + i + j * s) * 2 ^ (j * s)) := fun j => by
    rw [Nat.add_mul, Int.pow_add, show c * (t + 1) * s + j * s + i = c * (t + 1) * s + i + j * s by omega_using []]
    grind
  unfold hDig
  rw [isum, isum_congr (fun j _ => e j), isum_mul_left, isum_teeth, e]
  have htop : hEps B (c * (t + 1) * s + i + t * s) = if hTop B (t + 1) s c i then 1 else -1 := rfl
  have hl : hornerS (hBitN B) s (c * (t + 1) * s + i) t = hLow B (t + 1) s c i := rfl
  have hv : ∀ m, hVal (t + 1) s c m = 2 ^ (c * (t + 1) * s) * (2 ^ (t * s) + hSv s m t) := fun _ => rfl
  have hlt : hLow B (t + 1) s c i < 2 ^ t := hLow_lt B (t + 1) s c i
  rw [htop, hl, hv]
  unfold hIdx
  cases hTop B (t + 1) s c i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (t + 1 - 1) = t from rfl, hSv_compl s t _ hlt]
    grind
  · simp only [↓reduceIte]
    grind

/-! ## The rounds -/

/-- Round `i`'s digits, all combs'. -/
def hRound (B t s nc i : Nat) : Int := isum (fun c => hDig B t s c i) nc

/-- The digits of comb `j` on in round `i`. -/
def hPartT (B t s nc i j : Nat) : Int := isum (fun x => hDig B t s (j + x) i) (nc - j)

/-- The rounds from `r` on, by Horner's rule: `Σ_{r≤i<s} 2^(i-r) hRound i`. -/
def hHi (B t s nc r : Nat) : Int := isum (fun x => 2 ^ x * hRound B t s nc (r + x)) (s - r)

theorem hPartT_top (B t s nc i : Nat) : hPartT B t s nc i nc = 0 := by simp [hPartT, isum]

theorem hPartT_zero (B t s nc i : Nat) : hPartT B t s nc i 0 = hRound B t s nc i := by
  simp only [hPartT, hRound, Nat.sub_zero, Nat.zero_add]

theorem hPartT_step {B t s nc i j : Nat} (h1 : 1 ≤ j) (hj : j ≤ nc) :
    hPartT B t s nc i (j - 1) = hDig B t s (j - 1) i + hPartT B t s nc i j := by
  unfold hPartT
  rw [show nc - (j - 1) = nc - j + 1 by omega_using [h1, hj], isum_succ', Nat.add_zero]
  exact congrArg _ (isum_congr fun x _ => by rw [show j - 1 + (x + 1) = j + x by omega_using [h1]])

theorem hHi_top (B t s nc : Nat) : hHi B t s nc s = 0 := by simp [hHi, isum]

theorem hHi_step {B t s nc r : Nat} (hr : r < s) :
    hHi B t s nc r = hRound B t s nc r + 2 * hHi B t s nc (r + 1) := by
  unfold hHi
  rw [show s - r = s - (r + 1) + 1 by omega_using [hr], isum_succ', ← isum_mul_left]
  simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]
  exact congrArg _ (isum_congr fun x _ => by
    rw [Int.pow_succ, show r + (x + 1) = r + 1 + x by omega_using []]
    rw [Int.mul_comm (2 ^ x : Int) 2, Int.mul_assoc])

/-- All the rounds are the signs of the `N = nc t s` bits. -/
theorem hHi_zero (B t s nc : Nat) :
    hHi B t s nc 0 = 2 * ((B % 2 ^ (nc * t * s) : Nat) : Int) + 1 - 2 ^ (nc * t * s) := by
  rw [← isum_eps]
  unfold hHi hRound hDig
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [isum_block _ s (nc * t), isum_block _ t nc]
  -- Both sides as sums over `i < s`, `c < nc` and `j < t` of `ε 2^((ct+j)s+i)`.
  have e : ∀ i, 2 ^ i * isum (fun c => isum (fun j => hEps B ((c * t + j) * s + i) *
      2 ^ ((c * t + j) * s)) t) nc =
      isum (fun c => isum (fun j => hEps B ((c * t + j) * s + i) * 2 ^ ((c * t + j) * s + i)) t) nc := by
    intro i
    rw [← isum_mul_left]
    refine isum_congr fun c _ => ?_
    rw [← isum_mul_left]
    refine isum_congr fun j _ => ?_
    rw [Int.pow_add]; rw [Int.mul_comm (2 ^ i : Int), Int.mul_assoc]
  rw [isum_congr (fun i _ => e i)]
  rw [isum_swap (fun i c => isum (fun j => hEps B ((c * t + j) * s + i) * 2 ^ ((c * t + j) * s + i)) t) nc s]
  refine isum_congr fun c _ => ?_
  rw [isum_swap (fun i j => hEps B ((c * t + j) * s + i) * 2 ^ ((c * t + j) * s + i)) t s]

/-! ## The table and the result -/

/-- What the signed comb needs of its tables `tbl` and of `P`: `nc` tables of
`2^(t-1)` affine entries below `p`, entry `m` of table `c` the point
`[hVal t s c m]P`, `P` on the curve, `2 P = G` and `[n]P = O`. -/
structure HambOk (C : Curve) (P : Point C) (nc t s : Nat) (tbl : List (List (Nat × Nat))) : Prop where
  len : tbl.length = nc
  lenH : ∀ c < nc, (tbl.getD c []).length = 2 ^ (t - 1)
  lt : ∀ c < nc, ∀ m < 2 ^ (t - 1), (combAt tbl c m).1 < C.p ∧ (combAt tbl c m).2 < C.p
  entry : ∀ c < nc, ∀ m < 2 ^ (t - 1), zmul (hVal t s c m) P = ptN C (combAt tbl c m)
  onP : onCurve C P = true
  dbl : Spec.Weierstrass.add P P = G C
  ord : mul C.n P = .infinity

variable {C : Curve}

theorem negPt_negPt (Q : Point C) : negPt (negPt Q) = Q := by
  cases Q with
  | infinity => rfl
  | affine x y => show Point.affine x (- -y) = _; rw [Lean.Grind.AddCommGroup.neg_neg]

theorem zmul_neg (P : Point C) (z : Int) : zmul (-z) P = negPt (zmul z P) := by
  unfold zmul
  by_cases h0 : z = 0
  · subst h0; simp [negPt, Spec.Weierstrass.mul]
  · by_cases h : 0 ≤ z
    · have h' : ¬ 0 ≤ -z := by omega_using [h, h0]
      simp only [h, h', ↓reduceIte, Int.neg_neg]
    · have h' : 0 ≤ -z := by omega_using [h]
      simp only [h, h', ↓reduceIte, negPt_negPt]

/-- Comb `c`'s point in round `i`: its entry, negated for a clear top tooth. -/
theorem hDig_pt {P : Point C} {nc t s : Nat} {tbl : List (List (Nat × Nat))} (hT : HambOk C P nc t s tbl)
    (ht : 1 ≤ t) {c : Nat} (hc : c < nc) (B i : Nat) :
    zmul (hDig B t s c i) P = if hTop B t s c i then ptN C (combAt tbl c (hIdx B t s c i))
      else negPt (ptN C (combAt tbl c (hIdx B t s c i))) := by
  rw [hDig_eq ht, ← hT.entry c hc _ (hIdx_lt B t s c i)]
  cases hTop B t s c i
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]; exact zmul_neg P _
  · simp only [↓reduceIte, Int.one_mul]

/-- `[2 B + 1 - 2^N]P = [k]G` for `B = k + (2^N - 1 - n) / 2`, `k < n ≤ 2^N`
and `n` odd (and `N ≥ 1`). -/
theorem hamb_final (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) {k N : Nat} (hk : k < C.n)
    (hN : C.n ≤ 2 ^ N) (hN1 : 1 ≤ N) (hodd : C.n % 2 = 1) :
    zmul (2 * (((k + (2 ^ N - 1 - C.n) / 2) % 2 ^ N : Nat) : Int) + 1 - 2 ^ N) P = mul k (G C) := by
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
  have hB : k + (2 ^ N - 1 - C.n) / 2 < 2 ^ N := by omega_using [hk, hN, hodd, hpow]
  rw [Nat.mod_eq_of_lt hB]
  have e : 2 * ((k + (2 ^ N - 1 - C.n) / 2 : Nat) : Int) + 1 - 2 ^ N = 2 * (k : Int) - C.n := by
    have e0 : 2 * (k + (2 ^ N - 1 - C.n) / 2) + 1 + C.n = 2 * k + 2 ^ N := by omega_using [hk, hN, hodd, hpow]
    generalize k + (2 ^ N - 1 - C.n) / 2 = B at e0 ⊢
    have e1 := congrArg (fun x : Nat => (x : Int)) e0
    push_cast at e1
    omega_using [e1]
  rw [e]
  obtain ⟨A, _, f, hf⟩ := hC.group
  have hG : onCurve C (G C) = true := by rw [← h2]; exact hC.onCurve_add hP hP
  refine hf.inj (hC.onCurve_zmul hP _) (hC.onCurve_mul hG k) ?_
  have hO : f .infinity = 0 := by
    have := hf.mul hP 0
    rw [show mul 0 P = .infinity by rw [Spec.Weierstrass.mul]; simp, Int.natCast_zero,
      Lean.Grind.IntModule.zero_zsmul] at this
    exact this
  have fn : (C.n : Int) • f P = 0 := by rw [← hf.mul hP, hn, hO]
  have fG : f (G C) = f P + f P := by rw [← h2, hf.add hP hP]
  rw [hC.group_zmul hf hP, hf.mul hG, fG, Int.sub_eq_add_neg, Lean.Grind.IntModule.add_zsmul,
    Lean.Grind.IntModule.neg_zsmul, fn]
  rw [show (2 * (k : Int)) = (k : Int) + k by omega_using [], Lean.Grind.IntModule.add_zsmul,
    Lean.Grind.IntModule.zsmul_add, Lean.Grind.AddCommGroup.neg_zero, Lean.Grind.AddCommMonoid.add_zero]

end VG.Proof.Weierstrass
