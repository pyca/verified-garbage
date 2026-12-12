module

public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: any curve's signed comb whose combs read more bits than `n` has, apart from P-521's

/-!
# Which multiples of `n` are sums of digits times powers of four

The signed comb's mixed additions (`Proof/Weierstrass/Hamburg.lean`) fail
where a sum of the comb's digits, `Σ_{i<M} g_i 4^i` with each `g_i` in a set
`D i` (`±1`, or `2 ε + h`), is a multiple of the order `n`. When `4^M` is
below about `2 n` a bound on the sum rules that out; when it is not (P-521's
combs read more bits than `n` has), the sum is still at most `c (4^M - 1) / 3`
in size for digits at most `c`, so it can only be `j n` for `|j| ≤ J`, and
`decAll` lists every way of writing a number with such digits: one digit at a
time from the lowest, each `d ∈ D i` with `4 ∣ v - d`. The kernel then
evaluates, for each such `j`, what the digit lists of `j n` give
(`decCheck`), and `of_decCheck` turns that into a fact about every sum whose
digits are in the sets (`mem_decAll`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

/-- `Σ_{i<M} g (q + i) 4^i`. -/
def dsum (g : Nat → Int) (q M : Nat) : Int := isum (fun i => g (q + i) * 2 ^ (i * 2)) M

/-- The digits `g (q + i)` for `i < M`, lowest first. -/
def digs (g : Nat → Int) (q M : Nat) : List Int := (List.range M).map fun i => g (q + i)

/-- Every list `ds` of `M` digits, `ds_i ∈ D (q + i)`, with `Σ_i ds_i 4^i = v`. -/
def decAll (D : Nat → List Int) : Nat → Nat → Int → List (List Int)
  | _, 0, v => if v = 0 then [[]] else []
  | q, M + 1, v => (D q).flatMap fun d =>
      if (v - d) % 4 = 0 then (decAll D (q + 1) M ((v - d) / 4)).map (d :: ·) else []

/-- For each `j` with `|j| ≤ J`, every list of `M` digits in `D` whose sum is
`j n` satisfies `P`. -/
def decCheck (D : Nat → List Int) (M n J : Nat) (P : List Int → Bool) : Bool :=
  (List.range (2 * J + 1)).all fun i => (decAll D 0 M (((i : Int) - J) * n)).all P

theorem dsum_zero (g : Nat → Int) (q : Nat) : dsum g q 0 = 0 := rfl

theorem dsum_succ (g : Nat → Int) (q M : Nat) : dsum g q (M + 1) = g q + 4 * dsum g (q + 1) M := by
  unfold dsum
  rw [isum_succ', ← isum_mul_left]
  have e0 : g (q + 0) * 2 ^ (0 * 2) = g q := by
    rw [Nat.add_zero, Nat.zero_mul, Int.pow_zero, Int.mul_one]
  rw [e0]
  refine congrArg _ (isum_congr fun x _ => ?_)
  rw [show q + (x + 1) = q + 1 + x by omega_using [], show (x + 1) * 2 = x * 2 + 2 by omega_using [],
    Int.pow_add, show (2 : Int) ^ 2 = 4 from rfl]
  grind

theorem digs_succ (g : Nat → Int) (q M : Nat) : digs g q (M + 1) = g q :: digs g (q + 1) M := by
  unfold digs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  show g (q + (x + 1)) = g (q + 1 + x)
  rw [show q + (x + 1) = q + 1 + x by omega_using []]

/-- The digits of a sum are among the lists `decAll` gives for it. -/
theorem mem_decAll (D : Nat → List Int) (g : Nat → Int) :
    ∀ M q, (∀ i < M, g (q + i) ∈ D (q + i)) → digs g q M ∈ decAll D q M (dsum g q M)
  | 0, q, _ => by simp [digs, decAll, dsum_zero]
  | M + 1, q, h => by
    rw [digs_succ, dsum_succ, decAll, List.mem_flatMap]
    refine ⟨g q, by simpa using h 0 (by omega_using []), ?_⟩
    have e1 : g q + 4 * dsum g (q + 1) M - g q = 4 * dsum g (q + 1) M := by omega_using []
    rw [e1, Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by decide)]
    simp only [↓reduceIte]
    refine List.mem_map_of_mem (mem_decAll D g M (q + 1) fun i hi => ?_)
    have := h (i + 1) (by omega_using [hi])
    rwa [show q + (i + 1) = q + 1 + i by omega_using []] at this

/-- Digits at most `c` in size: `3 |Σ| ≤ c (4^M - 1)`. -/
theorem dsum_bound {g : Nat → Int} {c : Int} :
    ∀ M q, (∀ i < M, -c ≤ g (q + i) ∧ g (q + i) ≤ c) →
      3 * dsum g q M ≤ c * (2 ^ (M * 2) - 1) ∧ -(c * (2 ^ (M * 2) - 1)) ≤ 3 * dsum g q M
  | 0, q, _ => by simp [dsum_zero]
  | M + 1, q, h => by
    obtain ⟨a1, a2⟩ := dsum_bound M (q + 1) fun i hi => by
      have := h (i + 1) (by omega_using [hi])
      rwa [show q + (i + 1) = q + 1 + i by omega_using []] at this
    obtain ⟨b1, b2⟩ := h 0 (by omega_using [])
    rw [Nat.add_zero] at b1 b2
    have e : c * (2 ^ ((M + 1) * 2) - 1) = 4 * (c * (2 ^ (M * 2) - 1)) + 3 * c := by
      rw [show (M + 1) * 2 = M * 2 + 2 by omega_using [], Int.pow_add, show (2 : Int) ^ 2 = 4 from rfl]
      grind
    rw [dsum_succ, e]
    generalize c * (2 ^ (M * 2) - 1) = X at *
    generalize dsum g (q + 1) M = S at *
    constructor <;> omega_using [a1, a2, b1, b2]

/-- `|n m| < (J + 1) n` makes `|m| ≤ J`. -/
theorem abs_le_of_mul {n : Nat} {m : Int} {J : Nat} (h1 : (n : Int) * m < (J + 1) * n)
    (h2 : -((J + 1) * (n : Int)) < n * m) : -(J : Int) ≤ m ∧ m ≤ J := by
  have hn : (0 : Int) ≤ n := Int.natCast_nonneg n
  constructor
  · refine Int.not_lt.mp fun hm => ?_
    have : (n : Int) * m ≤ n * (-((J : Int) + 1)) := Int.mul_le_mul_of_nonneg_left (by omega_using [hm]) hn
    rw [Int.mul_neg, Int.mul_comm (n : Int) ((J : Int) + 1)] at this
    omega_using [this, h2]
  · refine Int.not_lt.mp fun hm => ?_
    have : (n : Int) * ((J : Int) + 1) ≤ n * m := Int.mul_le_mul_of_nonneg_left (by omega_using [hm]) hn
    rw [Int.mul_comm (n : Int) ((J : Int) + 1)] at this
    omega_using [this, h1]

/-- The check for the multiples `j n`, `|j| ≤ J`, of `n`: if a sum of digits in
`D`, at most `c` in size, is a multiple of `n`, and `c (4^M - 1) < 3 (J + 1) n`,
its digits satisfy `P`. -/
theorem of_decCheck {D : Nat → List Int} {M n J : Nat} {P : List Int → Bool}
    (hchk : decCheck D M n J P = true) {g : Nat → Int} {c : Int} (hD : ∀ i < M, g i ∈ D i)
    (hc : ∀ i < M, -c ≤ g i ∧ g i ≤ c) (hJ : c * (2 ^ (M * 2) - 1) < 3 * ((J + 1) * n))
    (hdvd : (n : Int) ∣ dsum g 0 M) : P (digs g 0 M) = true := by
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨b1, b2⟩ := dsum_bound (g := g) (c := c) M 0 fun i hi => by rw [Nat.zero_add]; exact hc i hi
  rw [hm] at b1 b2
  obtain ⟨l1, l2⟩ := abs_le_of_mul (n := n) (m := m) (J := J) (by omega_using [b1, hJ]) (by omega_using [b2, hJ])
  unfold decCheck at hchk
  rw [List.all_eq_true] at hchk
  have hi := hchk (m + J).toNat (List.mem_range.mpr (by omega_using [l1, l2]))
  rw [show (((m + J).toNat : Nat) : Int) - J = m by omega_using [l1], List.all_eq_true] at hi
  refine hi _ ?_
  rw [Int.mul_comm, ← hm]
  exact mem_decAll D g M 0 fun i hi => by rw [Nat.zero_add]; exact hD i hi

/-- The check with `P` false: no sum of digits in `D` is a multiple of `n`. -/
theorem ndvd_of_decCheck {D : Nat → List Int} {M n J : Nat} (hchk : decCheck D M n J (fun _ => false) = true)
    {g : Nat → Int} {c : Int} (hD : ∀ i < M, g i ∈ D i) (hc : ∀ i < M, -c ≤ g i ∧ g i ≤ c)
    (hJ : c * (2 ^ (M * 2) - 1) < 3 * ((J + 1) * n)) : ¬ (n : Int) ∣ dsum g 0 M :=
  fun h => Bool.false_ne_true (of_decCheck hchk hD hc hJ h)

/-! ## The scalar's low bits

The comb's first sums in round `0` are `2 k - n` less the digits of its
lowest combs, which read only the low bits of `B = k + c₀`: for each pattern
`e` of those bits, at most one `k < n` makes the sum a multiple of `n`, and
the kernel checks that `k + c₀`'s bits are not `e` (`evCheck`). -/

/-- The bits `0, 2, …, 2 (L - 1)` of `B`, as the bits `0, …, L - 1` of a number. -/
def evBits : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, B => B % 2 + 2 * evBits L (B / 4)

theorem evBits_lt : ∀ L B, evBits L B < 2 ^ L
  | 0, _ => Nat.one_pos
  | L + 1, B => by
    have := evBits_lt L (B / 4)
    rw [evBits, Nat.pow_succ]
    omega_using [this]

theorem testBit_evBits : ∀ L B m, m < L → (evBits L B).testBit m = B.testBit (m * 2)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, B, 0, _ => by
    rw [evBits, Nat.zero_mul, Nat.testBit_zero, Nat.testBit_zero,
      show (B % 2 + 2 * evBits L (B / 4)) % 2 = B % 2 by omega_using []]
  | L + 1, B, m + 1, h => by
    rw [evBits, Nat.testBit_add_one, show (B % 2 + 2 * evBits L (B / 4)) / 2 = evBits L (B / 4) by omega_using [],
      testBit_evBits L (B / 4) m (by omega_using [h]), show B / 4 = B / 2 ^ 2 from rfl, Nat.testBit_div_two_pow,
      show m * 2 + 2 = (m + 1) * 2 by omega_using []]

/-- Comb `c`'s digit in round `0` of two, with `t` teeth, from the bits
`c t, …, c t + t - 1` of `e` (those `evBits` gives). -/
def evDig (t c e : Nat) : Int :=
  isum (fun j => (if e.testBit (c * t + j) then 1 else -1) * 2 ^ ((c * t + j) * 2)) t

theorem hDig_evBits {t c L : Nat} (B : Nat) (h : c * t + t ≤ L) : hDig B t 2 c 0 = evDig t c (evBits L B) := by
  unfold hDig evDig
  refine isum_congr fun j hj => ?_
  rw [testBit_evBits L B (c * t + j) (by omega_using [h, hj]), Nat.add_zero]
  rfl

/-- For each pattern `e` of `L` bits, the `k` in `[0, n)` with `a k ≡ f e`
modulo `n` (`ai` the inverse of `a`) has other low bits in `k + c₀`. -/
def evCheck (n c0 L : Nat) (f : Nat → Int) (ai : Int) : Bool :=
  (List.range (2 ^ L)).all fun e => evBits L (((f e * ai) % (n : Int)).toNat + c0) != e

/-- No `k < n` has `n ∣ a k - f e` for `e` the low bits of `k + c₀`. -/
theorem of_evCheck {n c0 L : Nat} {f : Nat → Int} {a ai : Int} (hchk : evCheck n c0 L f ai = true)
    (hinv : (n : Int) ∣ a * ai - 1) {k : Nat} (hk : k < n) (hd : (n : Int) ∣ a * k - f (evBits L (k + c0))) :
    False := by
  generalize he : evBits L (k + c0) = e at hd
  have hlt : e < 2 ^ L := he ▸ evBits_lt L (k + c0)
  have h1 : (n : Int) ∣ (k : Int) - f e * ai := by
    have e1 : (k : Int) - f e * ai = ai * (a * k - f e) - (a * ai - 1) * k := by grind
    rw [e1]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hd) (Int.dvd_mul_of_dvd_left hinv)
  have hn0 : (0 : Int) < n := by omega_using [hk]
  have h2 : ((k : Int) % n) = (f e * ai) % n := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega_using [hk])] at h2
  unfold evCheck at hchk
  rw [List.all_eq_true] at hchk
  have := hchk e (List.mem_range.mpr hlt)
  rw [← h2, Int.toNat_natCast, he] at this
  simp at this

/-- If the first digit of `k + c₀` is `k - base`, its value `d` determines
`k = d + base`. Check the possible digits by their `t` even bits instead of
enumerating the whole interval of scalars. -/
theorem firstDigit_ne {t c0 k : Nat} (base : Nat) (allowed : Int → Prop)
    (check : ∀ e < 2 ^ t, let d := evDig t 0 e
      0 ≤ d + base → evBits t ((d + base).toNat + c0) = e → allowed d)
    (exclude : ¬ allowed ((k : Int) - base)) :
    hDig (k + c0) t 2 0 0 ≠ (k : Int) - base := by
  rw [hDig_evBits (L := t) _ (by omega_using [])]
  intro he
  have h := check _ (evBits_lt t (k + c0))
  dsimp only at h
  rw [he, Int.sub_add_cancel, Int.toNat_natCast] at h
  exact exclude (h (Int.natCast_nonneg _) rfl)

end VG.Proof.Weierstrass
