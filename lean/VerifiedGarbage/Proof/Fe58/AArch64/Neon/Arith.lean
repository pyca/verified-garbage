module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Rest
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The P-521 kernel's arithmetic

Untrusted: everything here is checked by Lean. The values of the kernel's limbs: a carry pass keeps a value modulo
`2⁵²² - 2`, a limb of 58 bits is two of 29, the columns of a square or a product sum to it modulo `2⁵²² - 2`, and the
limbs `fin` of the columns are under `2⁵⁹`.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64

/-- The value of the `n` limbs `x` in radix `B`. -/
def pv (B : Nat) (x : Nat → Nat) (n : Nat) : Nat := sumN (fun k => x k * B ^ k) n

/-! ## Sums -/

theorem sumN_congrN {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, f i = g i) → sumN f n = sumN g n
  | 0, _ => rfl
  | n + 1, h => by rw [sumN, sumN, sumN_congrN fun i hi => h i (by omega), h n (by omega)]

theorem sumN_first (f : Nat → Nat) : ∀ n, sumN f (n + 1) = f 0 + sumN (fun i => f (i + 1)) n
  | 0 => by simp only [sumN, Nat.zero_add, Nat.add_zero]
  | n + 1 => by rw [sumN, sumN_first f n, sumN]; omega

theorem sumN_cmul (c : Nat) (f : Nat → Nat) : ∀ n, c * sumN f n = sumN (fun i => c * f i) n
  | 0 => rfl
  | n + 1 => by rw [sumN, sumN, Nat.mul_add, sumN_cmul c f n]

theorem sumN_ex {Z : Nat} {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i < n, ∃ k, f i + Z * k = g i) →
    ∃ K, sumN f n + Z * K = sumN g n
  | 0, _ => ⟨0, rfl⟩
  | n + 1, h => by
    obtain ⟨K, hK⟩ := sumN_ex (n := n) fun i hi => h i (by omega)
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨K + k, by rw [sumN, sumN, ← hK, ← hk, Nat.mul_add]; omega⟩

theorem sumN_range (f : Nat → Nat) : ∀ n, ((List.range n).map f).sum = sumN f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sumN_range f n, sumN]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem sumN_flat (g : Nat → List Term) (h : Term → Nat) :
    ∀ n, (((List.range n).flatMap g).map h).sum = sumN (fun p => ((g p).map h).sum) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, sumN_flat g h n, sumN]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem sumN_zero (n : Nat) : sumN (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih]

/-! ## Carries -/

theorem cz_part (x : Nat → Nat) {B : Nat} (hB : 0 < B) (j : Nat) (hj : 1 ≤ j) :
    sumN (fun k => (if k = 0 then x 0 % B else x k % B + x (k - 1) / B) * B ^ k) j + x (j - 1) / B * B ^ j =
      sumN (fun k => x k * B ^ k) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · have := Nat.mod_add_div (x 0) B
      simp only [sumN, ↓reduceIte, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.pow_one]
      grind
    have ih := ih hj'
    rw [sumN, sumN, ite_eq_right_of_eq_false _ _ (eq_false (show j ≠ 0 by omega)), Nat.add_sub_cancel, ← ih, Nat.pow_succ]
    have := Nat.mod_add_div (x j) B
    grind

/-- A carry pass keeps the value modulo `B ^ n - 2`. -/
theorem cz_val {x : Nat → Nat} {n s Z : Nat} (hn : 1 ≤ n) (hZ : Z + 2 = (2 ^ s) ^ n)
    (hx : ∀ k < n, x k / 2 ^ s * 2 + 2 ^ s ≤ 2 ^ 64) :
    pv (2 ^ s) (cz x n s) n + x (n - 1) / 2 ^ s * Z = pv (2 ^ s) x n := by
  have hB : 0 < 2 ^ s := Nat.two_pow_pos s
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h0 : cz x (n' + 1) s 0 = x 0 % 2 ^ s + x n' / 2 ^ s * 2 := by
    have := hx n' (by omega)
    have := Nat.mod_lt (x 0) hB
    simp only [cz, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.mod_eq_of_lt (show x n' / 2 ^ s * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hk : ∀ k < n', cz x (n' + 1) s (k + 1) = x (k + 1) % 2 ^ s + x k / 2 ^ s := fun k hk => by
    have := hx k (by omega)
    have := Nat.mod_lt (x (k + 1)) hB
    simp only [cz, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt (by omega)
  have hp := cz_part x hB (n' + 1) (by omega)
  rw [sumN_first, sumN_first (fun k => x k * (2 ^ s) ^ k)] at hp
  unfold pv
  rw [sumN_first, sumN_first (fun k => x k * (2 ^ s) ^ k), ← hp, h0,
    sumN_congrN (f := fun i => cz x (n' + 1) s (i + 1) * (2 ^ s) ^ (i + 1))
      (g := fun i => (if i + 1 = 0 then x 0 % 2 ^ s else x (i + 1) % 2 ^ s + x (i + 1 - 1) / 2 ^ s) * (2 ^ s) ^ (i + 1))
      fun i hi => by rw [hk i hi, ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero i)), Nat.add_sub_cancel],
    Nat.add_sub_cancel, ← hZ]
  simp only [↓reduceIte, Nat.pow_zero, Nat.mul_one]
  grind

theorem cz_le {x : Nat → Nat} {n s k : Nat} (hk : k < n) (hx : ∀ k < n, x k / 2 ^ s * 2 + 2 ^ s ≤ 2 ^ 64) {D : Nat}
    (hD : ∀ k < n, x k / 2 ^ s ≤ D) : cz x n s k < 2 ^ s + 2 * D := by
  have hB : 0 < 2 ^ s := Nat.two_pow_pos s
  unfold cz
  split
  · have := hx (n - 1) (by omega)
    have := hD (n - 1) (by omega)
    have := Nat.mod_lt (x 0) hB
    rw [Nat.mod_eq_of_lt (show x (n - 1) / 2 ^ s * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have := hx (k - 1) (by omega)
    have := hD (k - 1) (by omega)
    have := Nat.mod_lt (x k) hB
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Limbs of 58 bits as pairs of 29 -/

theorem pv_pairs (z : Nat → Nat) (B : Nat) : ∀ n, pv B z (2 * n) = pv (B ^ 2) (fun t => z (2 * t) + z (2 * t + 1) * B) n
  | 0 => rfl
  | n + 1 => by
    have ih := pv_pairs z B n
    unfold pv at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumN, sumN, sumN, ih, ← Nat.pow_mul, Nat.pow_succ]
    grind

theorem hv_even (y : Nat → Nat → Nat) (e t : Nat) : hv y e (2 * t) = y e t % 2 ^ 29 := by
  unfold hv
  split
  · rw [show 2 * t / 2 = t by omega]
  · omega

theorem hv_odd (y : Nat → Nat → Nat) (e t : Nat) : hv y e (2 * t + 1) = y e t / 2 ^ 29 := by
  unfold hv
  split
  · omega
  · rw [show (2 * t + 1) / 2 = t by omega]

theorem pv_hv (y : Nat → Nat → Nat) (e : Nat) : pv (2 ^ 29) (hv y e) 18 = pv (2 ^ 58) (y e) 9 := by
  rw [show (18 : Nat) = 2 * 9 from rfl, pv_pairs, show ((2 : Nat) ^ 29) ^ 2 = 2 ^ 58 by rw [← Nat.pow_mul]]
  unfold pv
  exact sumN_congrN fun t _ => by dsimp only; rw [hv_even, hv_odd, Nat.mod_add_div']

/-! ## Columns -/

theorem sumN_ite (v X c : Nat) : ∀ n, c < n → sumN (fun k => (if c = k then v else 0) * X ^ k) n = v * X ^ c
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rw [sumN]
    by_cases hc : c = n
    · subst hc
      rw [sumN_congrN (g := fun _ => 0) fun k hk => by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.zero_mul],
        sumN_zero, Nat.zero_add]
      simp only [↓reduceIte]
    · rw [sumN_ite v X c n (by omega), ite_eq_right_of_eq_false _ _ (eq_false hc), Nat.zero_mul, Nat.add_zero]

theorem csum_cons (A B : Nat → Nat → Nat) (e : Nat) (t : Term) (ts : List Term) (col : Nat) :
    csum A B e (t :: ts) col = (if t.col = col then tv A B e t else 0) + csum A B e ts col := by
  rw [show t :: ts = [t] ++ ts from rfl, csum_append, csum_single]

/-- The value of the columns: each term at its column. -/
theorem pv_csum (A B : Nat → Nat → Nat) (e X : Nat) :
    ∀ ts : List Term, (∀ t ∈ ts, t.col < 18) → pv X (csum A B e ts) 18 = (ts.map fun t => tv A B e t * X ^ t.col).sum
  | [], _ => by unfold pv; simp only [csum_nil, Nat.zero_mul]; exact sumN_zero 18
  | t :: ts, h => by
    have ih := pv_csum A B e X ts fun t ht => h t (List.mem_cons_of_mem _ ht)
    unfold pv at *
    simp only [csum_cons, Nat.add_mul]
    rw [sumN_add, sumN_ite _ _ _ 18 (h t List.mem_cons_self), ih, List.map_cons, List.sum_cons]

/-- A term's value, at its column, modulo `X ^ 18 - 2`. -/
theorem term_val (A B : Nat → Nat → Nat) (e p q c : Nat) {Z X : Nat} (hZ : Z + 2 = X ^ 18) :
    ∃ k, tv A B e (term p q c) * X ^ (term p q c).col + Z * k = c * A e p * B e q * X ^ (p + q) := by
  unfold term
  split
  · exact ⟨0, by simp only [tv, Nat.mul_zero, Nat.add_zero]⟩
  · obtain ⟨s, hs⟩ : ∃ s, p + q = s + 18 := ⟨p + q - 18, by omega⟩
    refine ⟨c * A e p * B e q * X ^ s, ?_⟩
    simp only [tv, hs, Nat.add_sub_cancel, Nat.pow_add, ← hZ]
    grind

/-- The columns of a product. -/
theorem mul_ident (A B : Nat → Nat → Nat) (e : Nat) {Z X : Nat} (hZ : Z + 2 = X ^ 18) :
    ∃ K, (mulTerms.map fun t => tv A B e t * X ^ t.col).sum + Z * K = pv X (A e) 18 * pv X (B e) 18 := by
  rw [mulTerms, sumN_flat]
  simp only [List.map_map, Function.comp_def, sumN_range]
  have r : pv X (A e) 18 * pv X (B e) 18 = sumN (fun p => sumN (fun q => A e p * X ^ p * (B e q * X ^ q)) 18) 18 := by
    unfold pv
    rw [Nat.mul_comm, sumN_cmul]
    exact sumN_congrN fun p _ => by rw [Nat.mul_comm, sumN_cmul]
  rw [r]
  refine sumN_ex fun p _ => sumN_ex fun q _ => ?_
  obtain ⟨k, hk⟩ := term_val A B e p q 1 hZ
  exact ⟨k, by rw [hk, Nat.one_mul, Nat.pow_add]; ac_rfl⟩

/-- The tail of an operand, from limb `p`. -/
abbrev tl (a : Nat → Nat) (X p : Nat) : Nat := sumN (fun j => a (p + j) * X ^ (p + j)) (18 - p)

theorem tl_succ (a : Nat → Nat) (X : Nat) {p : Nat} (hp : p < 18) : tl a X p = a p * X ^ p + tl a X (p + 1) := by
  simp only [tl]
  rw [show 18 - p = 18 - (p + 1) + 1 by omega, sumN_first, Nat.add_zero]
  exact congrArg _ (sumN_congrN fun i _ => by rw [show p + (i + 1) = p + 1 + i by omega])

/-- Row `p` of a square: its terms of limb `p` and limbs from `p`. -/
abbrev row (a : Nat → Nat) (X p : Nat) : Nat :=
  sumN (fun j => (if j = 0 then 1 else 2) * a p * a (p + j) * X ^ (p + (p + j))) (18 - p)

theorem row_eq (a : Nat → Nat) (X : Nat) {p : Nat} (hp : p < 18) :
    row a X p = a p * a p * X ^ (p + p) + 2 * (a p * X ^ p) * tl a X (p + 1) := by
  simp only [row, tl]
  rw [show 18 - p = 18 - (p + 1) + 1 by omega, sumN_first]
  simp only [↓reduceIte, Nat.add_zero, Nat.one_mul]
  rw [sumN_cmul]
  exact congrArg _ (sumN_congrN fun i _ => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.add_one_ne_zero i)), show p + (i + 1) = p + 1 + i by omega, Nat.pow_add]
    ac_rfl)

theorem rows_sum (a : Nat → Nat) (X : Nat) : ∀ n ≤ 18, sumN (row a X) n + tl a X n * tl a X n = tl a X 0 * tl a X 0
  | 0, _ => by rw [sumN, Nat.zero_add]
  | n + 1, h => by
    have ih := rows_sum a X n (by omega)
    have e1 := tl_succ a X (show n < 18 by omega)
    have e2 := row_eq a X (show n < 18 by omega)
    rw [sumN, ← ih, e1, e2, Nat.pow_add]
    grind

/-- The columns of a square. -/
theorem sq_ident (A : Nat → Nat → Nat) (e : Nat) {Z X : Nat} (hZ : Z + 2 = X ^ 18) :
    ∃ K, (sqTerms.map fun t => tv A A e t * X ^ t.col).sum + Z * K = pv X (A e) 18 * pv X (A e) 18 := by
  rw [sqTerms, sumN_flat]
  simp only [List.map_map, Function.comp_def, sumN_range]
  have r : pv X (A e) 18 * pv X (A e) 18 = sumN (row (A e) X) 18 := by
    have := rows_sum (A e) X 18 (Nat.le_refl _)
    have t18 : tl (A e) X 18 = 0 := rfl
    have t0 : tl (A e) X 0 = pv X (A e) 18 := by simp only [tl, pv, Nat.zero_add, Nat.sub_zero]
    rw [t18, Nat.mul_zero, Nat.add_zero, t0] at this
    exact this.symm
  rw [r]
  refine sumN_ex fun p _ => sumN_ex fun j _ => ?_
  exact term_val A A e p (p + j) _ hZ

/-! ## Bounds of the columns -/

/-- The weight of column `col`: the multiples of its terms. -/
def wt (ts : List Term) (col : Nat) : Nat := ((ts.filter fun t => t.col == col).map Term.c).sum

theorem csum_le {A B : Nat → Nat → Nat} {e : Nat} (col : Nat) : ∀ {ts : List Term},
    (∀ t ∈ ts, A e t.p ≤ 2 ^ 29 ∧ B e t.q ≤ 2 ^ 29) → csum A B e ts col ≤ wt ts col * 2 ^ 58
  | [], _ => Nat.zero_le _
  | t :: ts, h => by
    have ih := csum_le col (ts := ts) fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ⟨ha, hb⟩ := h t List.mem_cons_self
    have hab : A e t.p * B e t.q ≤ 2 ^ 58 := Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)
    rw [csum_cons]
    simp only [wt, List.filter_cons] at ih ⊢
    by_cases hc : t.col = col
    · simp only [hc, ↓reduceIte, BEq.rfl, List.map_cons, List.sum_cons, Nat.add_mul, tv, Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hab) ih
    · simp only [hc, ↓reduceIte, beq_iff_eq, Nat.zero_add]
      exact ih

theorem sq_wt : ∀ k < 18, wt sqTerms k ≤ 35 := by lit_decide

theorem mul_wt : ∀ k < 18, wt mulTerms k ≤ 35 := by lit_decide

theorem term_col {p q c : Nat} (hp : p < 18) (hq : q < 18) : (term p q c).col < 18 := by
  unfold term; split <;> dsimp only <;> omega

theorem sq_col : ∀ t ∈ sqTerms, t.col < 18 := by
  intro t ht
  simp only [sqTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, j, hj, rfl⟩ := ht
  exact term_col hp (by omega)

theorem mul_col : ∀ t ∈ mulTerms, t.col < 18 := by
  intro t ht
  simp only [mulTerms, List.mem_flatMap, List.mem_range, List.mem_map] at ht
  obtain ⟨p, hp, q, hq, rfl⟩ := ht
  exact term_col hp hq

/-! ## The results -/

theorem pow522 : ((2 : Nat) ^ 58) ^ 9 = (2 ^ 29) ^ 18 := by rw [← Nat.pow_mul]

/-- The limbs of columns under `2⁶⁴`: under `2⁵⁹`, and of their value modulo `2⁵²² - 2`. -/
theorem fin_res {x : Nat → Nat} (hx : ∀ k < 18, x k < 2 ^ 64) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    (∀ i < 9, fin x i < 2 ^ 59) ∧ ∃ K, num (fin x) + Z * K = pv (2 ^ 29) x 18 := by
  have hZ' : Z + 2 = (2 ^ 29) ^ 18 := by rw [hZ, pow522]
  have hbx : ∀ k < 18, x k / 2 ^ 29 * 2 + 2 ^ 29 ≤ 2 ^ 64 := fun k hk => by have := hx k hk; omega
  have hy : ∀ k < 18, cz x 18 29 k < 2 ^ 29 + 2 * 2 ^ 35 :=
    fun k hk => cz_le hk hbx fun k hk => by have := hx k hk; omega
  have hby : ∀ k < 18, cz x 18 29 k / 2 ^ 29 * 2 + 2 ^ 29 ≤ 2 ^ 64 := fun k hk => by have := hy k hk; omega
  have hz : ∀ k < 18, cz (cz x 18 29) 18 29 k < 2 ^ 29 + 2 * 129 :=
    fun k hk => cz_le hk hby fun k hk => by have := hy k hk; omega
  have hf : ∀ i < 9, fin x i = cz (cz x 18 29) 18 29 (2 * i) + cz (cz x 18 29) 18 29 (2 * i + 1) * 2 ^ 29 := fun i hi => by
    have := hz (2 * i) (by omega)
    have := hz (2 * i + 1) (by omega)
    unfold fin
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i hi => ?_, ?_⟩
  · have := hz (2 * i) (by omega)
    have := hz (2 * i + 1) (by omega)
    rw [hf i hi]
    omega
  · have v1 := cz_val (x := x) (by decide) hZ' hbx
    have v2 := cz_val (x := cz x 18 29) (by decide) hZ' hby
    have e : num (fin x) = pv (2 ^ 29) (cz (cz x 18 29) 18 29) 18 := by
      rw [show (18 : Nat) = 2 * 9 from rfl, pv_pairs, show ((2 : Nat) ^ 29) ^ 2 = 2 ^ 58 by rw [← Nat.pow_mul]]
      exact sumN_congrN fun i hi => by rw [hf i hi]
    refine ⟨cz x 18 29 (18 - 1) / 2 ^ 29 + x (18 - 1) / 2 ^ 29, ?_⟩
    rw [e, ← v1, ← v2, Nat.mul_add, Nat.mul_comm Z, Nat.mul_comm Z]
    omega

theorem hv_le' {y : Nat → Nat → Nat} {e : Nat} {L : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61)
    (hy : ∀ t < 9, y e t = cz L 9 58 t) {q : Nat} (hq : q < 18) : hv y e q ≤ 2 ^ 29 := by
  have := cz58_lt hL (k := q / 2) (by omega)
  rw [← hy _ (by omega)] at this
  unfold hv
  split <;> omega

theorem lim_val {L : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {y : Nat → Nat → Nat}
    {e : Nat} (hy : ∀ t < 9, y e t = cz L 9 58 t) : pv (2 ^ 29) (hv y e) 18 + L 8 / 2 ^ 58 * Z = num L := by
  rw [pv_hv, show pv (2 ^ 58) (y e) 9 = pv (2 ^ 58) (cz L 9 58) 9 from sumN_congrN fun t ht => by rw [hy t ht]]
  exact cz_val (by decide) hZ fun k hk => by have := hL k hk; omega

/-- A square's limbs: under `2⁵⁹`, and `L²` modulo `2⁵²² - 2`. -/
theorem sq_res {y : Nat → Nat → Nat} {e : Nat} {L : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61)
    (hy : ∀ t < 9, y e t = cz L 9 58 t) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    (∀ i < 9, fin (fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64) i < 2 ^ 59) ∧
      ∃ K K', num (fin (fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64)) + Z * K = num L * num L + Z * K' := by
  have hcs : ∀ k < 18, csum (hv y) (hv y) e sqTerms k < 2 ^ 64 := fun k hk => by
    have := csum_le (A := hv y) (B := hv y) (e := e) k (ts := sqTerms) fun t ht =>
      ⟨hv_le' hL hy (sq_facts t ht).1, hv_le' hL hy (sq_facts t ht).2.1⟩
    have := sq_wt k hk
    have : wt sqTerms k * 2 ^ 58 ≤ 35 * 2 ^ 58 := Nat.mul_le_mul_right _ this
    omega
  obtain ⟨hlt, K1, h1⟩ := fin_res (x := fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64) (fun k _ => Nat.mod_lt _ (by decide)) hZ
  have hZ' : Z + 2 = (2 ^ 29) ^ 18 := by rw [hZ, pow522]
  obtain ⟨K2, h2⟩ := sq_ident (hv y) e hZ'
  have h3 : pv (2 ^ 29) (fun k => csum (hv y) (hv y) e sqTerms k % 2 ^ 64) 18 =
      (sqTerms.map fun t => tv (hv y) (hv y) e t * (2 ^ 29) ^ t.col).sum := by
    rw [← pv_csum _ _ _ _ _ sq_col]
    exact sumN_congrN fun k hk => by dsimp only; rw [Nat.mod_eq_of_lt (hcs k hk)]
  have h4 := lim_val hL hZ hy
  rw [h3] at h1
  refine ⟨hlt, ?_⟩
  rw [← h4]
  generalize num (fin _) = F at h1 ⊢
  generalize (sqTerms.map fun t => tv (hv y) (hv y) e t * (2 ^ 29) ^ t.col).sum = S at h1 h2
  generalize pv (2 ^ 29) (hv y e) 18 = P at h2 ⊢
  generalize L 8 / 2 ^ 58 = d
  exact ⟨K1 + K2 + 2 * d * P + d * d * Z, 0, by grind⟩

/-- A product's limbs: under `2⁵⁹`, and `L L'` modulo `2⁵²² - 2`. -/
theorem mul_res {y y' : Nat → Nat → Nat} {e : Nat} {L L' : Nat → Nat} (hL : ∀ k < 9, L k < 2 ^ 61)
    (hL' : ∀ k < 9, L' k < 2 ^ 61) (hy : ∀ t < 9, y e t = cz L 9 58 t) (hy' : ∀ t < 9, y' e t = cz L' 9 58 t) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    (∀ i < 9, fin (fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64) i < 2 ^ 59) ∧
      ∃ K K', num (fin (fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64)) + Z * K = num L * num L' + Z * K' := by
  have hcs : ∀ k < 18, csum (hv y) (hv y') e mulTerms k < 2 ^ 64 := fun k hk => by
    have := csum_le (A := hv y) (B := hv y') (e := e) k (ts := mulTerms) fun t ht =>
      ⟨hv_le' hL hy (mul_facts t ht).1, hv_le' hL' hy' (mul_facts t ht).2.1⟩
    have := mul_wt k hk
    have : wt mulTerms k * 2 ^ 58 ≤ 35 * 2 ^ 58 := Nat.mul_le_mul_right _ this
    omega
  obtain ⟨hlt, K1, h1⟩ := fin_res (x := fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64) (fun k _ => Nat.mod_lt _ (by decide)) hZ
  have hZ' : Z + 2 = (2 ^ 29) ^ 18 := by rw [hZ, pow522]
  obtain ⟨K2, h2⟩ := mul_ident (hv y) (hv y') e hZ'
  have h3 : pv (2 ^ 29) (fun k => csum (hv y) (hv y') e mulTerms k % 2 ^ 64) 18 =
      (mulTerms.map fun t => tv (hv y) (hv y') e t * (2 ^ 29) ^ t.col).sum := by
    rw [← pv_csum _ _ _ _ _ mul_col]
    exact sumN_congrN fun k hk => by dsimp only; rw [Nat.mod_eq_of_lt (hcs k hk)]
  have h4 := lim_val hL hZ hy
  have h4' := lim_val hL' hZ hy'
  rw [h3] at h1
  refine ⟨hlt, ?_⟩
  rw [← h4, ← h4']
  generalize num (fin _) = F at h1 ⊢
  generalize (mulTerms.map fun t => tv (hv y) (hv y') e t * (2 ^ 29) ^ t.col).sum = S at h1 h2
  generalize pv (2 ^ 29) (hv y e) 18 = P at h2 ⊢
  generalize pv (2 ^ 29) (hv y' e) 18 = P' at h2 ⊢
  generalize L 8 / 2 ^ 58 = d
  generalize L' 8 / 2 ^ 58 = d'
  exact ⟨K1 + K2 + d * P' + d' * P + d * d' * Z, 0, by grind⟩

/-- Two squares, as `Res`: `f₁²` into slot `o₁`, `f₂²` into `o₂`. -/
theorem sqr2_res {b : Area} {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ f₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (sqr2 f₁ f₂ o₁ o₂)) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl f₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl f₂)) m' ∧ Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  refine T.mono (sqr2_ok h0 hC hn hf₁ hf₂ hs₁ hs₂ he₁ he₂ hne hn₁ hn₂) fun m' ⟨l, f⟩ => ⟨?_, ?_, f⟩
  · obtain ⟨lt, K, K', h⟩ := sq_res (y := pY m.sl f₁ f₂) (e := 0) (fun k hk => limF_lt hf₁ hs₁.lt hk) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₁ + i)).toNat < _
      rw [(l i hi).1]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).1]; exact h
  · obtain ⟨lt, K, K', h⟩ := sq_res (y := pY m.sl f₁ f₂) (e := 1) (fun k hk => limF_lt hf₂ hs₂.lt hk) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₂ + i)).toNat < _
      rw [(l i hi).2]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).2]; exact h

/-- Two products, as `Res`: `f₁ g₁` into slot `o₁`, `f₂ g₂` into `o₂`. -/
theorem mul2_res {b : Area} {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂)
    (hl₁ : ∀ n ∈ rdF g₁, 9 * n + 9 ≤ SL / 8) (hl₂ : ∀ n ∈ rdF g₂, 9 * n + 9 ≤ SL / 8) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (mul2 f₁ g₁ f₂ g₂ o₁ o₂)) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl g₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl g₂)) m' ∧ Fv (fun r => r ≤ 28) (rsW o₁ o₂) m m' := by
  refine T.mono (mul2_ok h0 hC hn hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hl₁ hl₂ he₁ he₂ hne hn₁ hn₂) fun m' ⟨l, f⟩ => ⟨?_, ?_, f⟩
  · obtain ⟨lt, K, K', h⟩ := mul_res (y := pY m.sl f₁ f₂) (y' := pY m.sl g₁ g₂) (e := 0) (fun k hk => limF_lt hf₁ hs₁.lt hk) (fun k hk => limF_lt hg₁ ht₁.lt hk)
      (fun t _ => rfl) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₁ + i)).toNat < _
      rw [(l i hi).1]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).1]; exact h
  · obtain ⟨lt, K, K', h⟩ := mul_res (y := pY m.sl f₁ f₂) (y' := pY m.sl g₁ g₂) (e := 1) (fun k hk => limF_lt hf₂ hs₂.lt hk) (fun k hk => limF_lt hg₂ ht₂.lt hk)
      (fun t _ => rfl) (fun t _ => rfl) hZ
    refine ⟨fun i hi => ?_, K, K', ?_⟩
    · show (m'.w (9 * o₂ + i)).toNat < _
      rw [(l i hi).2]; exact lt i hi
    · rw [num_congr fun i hi => (l i hi).2]; exact h

end VG.Proof.Fe58.AArch64.Neon
