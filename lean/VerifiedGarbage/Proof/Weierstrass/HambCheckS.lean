module

public import VerifiedGarbage.Proof.Weierstrass.HambCheck
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The signed comb's scaled rows

A comb whose top combs are summed without doublings (`TCombCfg.combC`,
`Impl/Weierstrass/Arm/TCombHC.lean`) reads round `i`'s top entry, `2^i`
times comb `nc - 1`'s, from row `nc - 1 + i`: after the `nc` combs' rows
the table has `s - 1` more, row `k` comb `nc - 1`'s entries times
`2^(k + 1)` (`HambS`). Each is a row whose lowest tooth is `[2^q0]P`, for
`q0 = (nc - 1) t s + k + 1` (`hValQ`), checked as `hambChecks` checks a
comb's (`hambRowChecks`, through its own partial sums), with the same
powers: `hambChecksS` gives `HambOk` and `HambS`.
The comb then reads its rows from `tbl ++ S`: comb `c`'s signed point from row
`c` (`hDig_ptF`), round `i`'s top digit times `2^i` from row `J - 1 + i`
(`hDig_topF`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- Entry `m` of a row whose lowest tooth is `2^q0`:
`2^q0 (2^((t-1)s) + Σ_{j<t-1} (2 m_j - 1) 2^(js))`. -/
def hValQ (t s q0 m : Nat) : Int := 2 ^ q0 * (2 ^ ((t - 1) * s) + hSv s m (t - 1))

/-- The scaled rows `S` of the top comb `nc - 1`: row `k` holds its entries
times `2^(k + 1)`, for `k < s - 1`. -/
structure HambS (C : Curve) (P : Point C) (nc t s : Nat) (S : List (List (Nat × Nat))) : Prop where
  len : S.length = s - 1
  lenH : ∀ k < s - 1, (S.getD k []).length = 2 ^ (t - 1)
  lt : ∀ k < s - 1, ∀ m < 2 ^ (t - 1), (combAt S k m).1 < C.p ∧ (combAt S k m).2 < C.p
  entry : ∀ k < s - 1, ∀ m < 2 ^ (t - 1), zmul (2 ^ (k + 1) * hVal t s (nc - 1) m) P = ptN C (combAt S k m)

/-- The checks of a row `row` whose lowest tooth is `[2^q0]P`, through the
partial sums `z` of its entry `0`, with the powers `pw` (rows of `t s`) below
`N`. -/
def hambRowChecks (C : Curve) (t s N : Nat) (pw : List (List (Nat × Nat))) (q0 : Nat)
    (row z : List (Nat × Nat)) : Bool :=
  let L := t * s
  let lt := fun (q : Nat × Nat) => decide (q.1 < C.p) && decide (q.2 < C.p)
  decide (q0 + (t - 1) * s < N) &&
  row.length == 2 ^ (t - 1) && row.all lt && z.length == t && z.all lt &&
  z.getD 0 (0, 0) == hPw pw L (q0 + (t - 1) * s) &&
  (List.range (t - 1)).all (fun j => chordOk C.p (z.getD j (0, 0)).1 (z.getD j (0, 0)).2
    (negN C.p (hPw pw L (q0 + j * s))).1 (negN C.p (hPw pw L (q0 + j * s))).2
    (z.getD (j + 1) (0, 0)).1 (z.getD (j + 1) (0, 0)).2) &&
  z.getD (t - 1) (0, 0) == row.getD 0 (0, 0) &&
  (List.range (2 ^ (t - 1) - 1)).all fun m' =>
    chordOk C.p (combLookup row (m' + 1 - 2 ^ (m' + 1).log2)).1 (combLookup row (m' + 1 - 2 ^ (m' + 1).log2)).2
      (hPw pw L (q0 + (m' + 1).log2 * s + 1)).1 (hPw pw L (q0 + (m' + 1).log2 * s + 1)).2
      (combLookup row (m' + 1)).1 (combLookup row (m' + 1)).2

/-- `hambChecks`, and the scaled rows `S` through their partial sums `zsS`. -/
def hambChecksS (C : Curve) (nc t s nb : Nat) (gh : Nat × Nat) (pw zs tbl zsS S : List (List (Nat × Nat))) :
    Bool :=
  hambChecks C nc t s nb gh pw zs tbl && S.length == s - 1 &&
  (List.range (s - 1)).all fun k =>
    hambRowChecks C t s (nc * (t * s)) pw ((nc - 1) * t * s + (k + 1)) (S.getD k []) (zsS.getD k [])

/-! ## The values -/

theorem hValQ_zero (t s q0 : Nat) : hValQ t s q0 0 =
    2 ^ (q0 + (t - 1) * s) - isum (fun j => 2 ^ (q0 + j * s)) (t - 1) := by
  rw [hValQ, hSv_zero, Int.pow_add, Int.mul_add, Int.mul_neg, ← isum_mul_left]
  rw [isum_congr (g := fun j => (2 : Int) ^ (q0 + j * s)) fun j _ => by rw [Int.pow_add]]
  omega_using []

theorem hValQ_add_pow {t s q0 b x : Nat} (hb : b < t - 1) (hx : x < 2 ^ b) :
    hValQ t s q0 (x + 2 ^ b) = hValQ t s q0 x + 2 ^ (q0 + b * s + 1) := by
  rw [hValQ, hValQ, hSv_add_pow s b (t - 1) x hb hx, Int.pow_succ, Int.pow_add]
  grind

theorem hVal_scale (t s c k m : Nat) : 2 ^ k * hVal t s c m = hValQ t s (c * t * s + k) m := by
  rw [hVal, hValQ, Int.pow_add, ← Int.mul_assoc, Int.mul_comm (2 ^ k)]

/-! ## Soundness -/

/-- A row's checks give its entries, from the powers. -/
theorem hamb_row_of_check (hC : Law C) {P : Point C} (hon : onCurve C P = true) {t s N q0 : Nat}
    {pw : List (List (Nat × Nat))} {row z : List (Nat × Nat)} (ht : 2 ≤ t) (hs : 1 ≤ s)
    (hpow : ∀ q < N, zmul ((2 : Int) ^ q) P = ptN C (hPw pw (t * s) q))
    (hplt : ∀ q < N, (hPw pw (t * s) q).1 < C.p ∧ (hPw pw (t * s) q).2 < C.p)
    (h : hambRowChecks C t s N pw q0 row z = true) :
    row.length = 2 ^ (t - 1) ∧
    (∀ m < 2 ^ (t - 1), (row.getD m (0, 0)).1 < C.p ∧ (row.getD m (0, 0)).2 < C.p) ∧
    ∀ m < 2 ^ (t - 1), zmul (hValQ t s q0 m) P = ptN C (row.getD m (0, 0)) := by
  simp only [hambRowChecks, combLookup_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hN, hrl, hrlt, hzl, hzlt, hz0, hzc, hzt, hent⟩ := h
  have hq : ∀ j < t, q0 + j * s < N := fun j hj => by
    have : j * s ≤ (t - 1) * s := Nat.mul_le_mul_right s (by omega_using [hj])
    omega_using [this, hN]
  have hzlt' : ∀ j < t, (z.getD j (0, 0)).1 < C.p ∧ (z.getD j (0, 0)).2 < C.p :=
    fun j hj => hzlt _ (getD_mem' (by rw [hzl]; exact hj))
  have hrlt' : ∀ m < 2 ^ (t - 1), (row.getD m (0, 0)).1 < C.p ∧ (row.getD m (0, 0)).2 < C.p :=
    fun m hm => hrlt _ (getD_mem' (by rw [hrl]; exact hm))
  refine ⟨hrl, hrlt', ?_⟩
  -- The partial sums.
  have hz : ∀ j < t, zmul (2 ^ (q0 + (t - 1) * s) - isum (fun j => 2 ^ (q0 + j * s)) j) P =
      ptN C (z.getD j (0, 0)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [isum, Int.sub_zero, hpow _ (hq _ (by omega_using [ht])), hz0]
    | succ j ih =>
      intro hj
      rw [isum, show ∀ a b c : Int, a - (b + c) = a - b + -c from fun a b c => by omega_using [],
        ← hC.add_zmul hon, ih (by omega_using [hj]), zmul_neg, hpow _ (hq _ (by omega_using [hj])),
        negPt_ptN (hplt _ (hq _ (by omega_using [hj]))).2]
      have hpl := hplt _ (hq j (by omega_using [hj]))
      exact hC.chord (hzlt' j (by omega_using [hj])).1 hpl.1 (hzlt' j (by omega_using [hj])).2
        (hzlt' (j + 1) hj).1 (hzc j (by omega_using [hj]))
  have h0 : zmul (hValQ t s q0 0) P = ptN C (row.getD 0 (0, 0)) := by
    rw [hValQ_zero, hz (t - 1) (by omega_using [ht])]
    exact congrArg (ptN C) hzt
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact h0
    · have hb1 := Nat.log2_self_le (Nat.ne_of_gt h)
      have hb2 := Nat.lt_log2_self (n := m)
      have hbt : m.log2 < t - 1 := by
        have := Nat.lt_of_le_of_lt hb1 hm
        exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
      have hx : m - 2 ^ m.log2 < 2 ^ m.log2 := by rw [Nat.pow_succ] at hb2; omega_using [hb1, hb2]
      have em : m = m - 2 ^ m.log2 + 2 ^ m.log2 := by omega_using [hb1]
      have hm' : m - 2 ^ m.log2 < m := by have := Nat.two_pow_pos m.log2; omega_using [this, hb1]
      have hqb : q0 + m.log2 * s + 1 < N := by
        have := hq (m.log2 + 1) (by omega_using [hbt])
        rw [Nat.succ_mul] at this; omega_using [this, hs]
      rw [em, hValQ_add_pow hbt hx, ← hC.add_zmul hon, ih _ hm' (by omega_using [hm', hm]), hpow _ hqb]
      have hc := hent (m - 1) (by omega_using [h, hm])
      rw [Nat.sub_add_cancel h] at hc
      rw [← em]
      have hpl := hplt _ hqb
      exact hC.chord (hrlt' _ (by omega_using [hm', hm])).1 hpl.1 (hrlt' _ (by omega_using [hm', hm])).2
        (hrlt' m hm).1 hc

/-- The checks give `HambOk` of the combs' rows and `HambS` of the scaled ones. -/
theorem hambOkS_of_check (hC : Law C) {nc t s nb : Nat} {gh : Nat × Nat}
    {pw zs tbl zsS S : List (List (Nat × Nat))}
    (h : hambChecksS C nc t s nb gh pw zs tbl zsS S = true) :
    HambOk C (ptN C gh) nc t s tbl ∧ HambS C (ptN C gh) nc t s S := by
  simp only [hambChecksS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hm, hSl⟩, hrows⟩ := h
  have hok := hambOk_of_check hC hm
  refine ⟨hok, ?_⟩
  simp only [hambChecks, combLookup_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at hm
  obtain ⟨-, -, hon, -, -, ht, hs, -, hp0, -, hplt, htan, -⟩ := hm
  have hpow : ∀ q < nc * (t * s), zmul ((2 : Int) ^ q) (ptN C gh) = ptN C (hPw pw (t * s) q) := by
    intro q
    induction q with
    | zero => intro _; rw [Int.pow_zero, zmul_one, hp0]
    | succ q ih =>
      intro hq
      have := ih (by omega_using [hq])
      rw [Int.pow_succ, Int.mul_comm, Int.two_mul, ← hC.add_zmul hon, this]
      exact hC.tangent (hplt _ hq).1 (htan q (by omega_using [hq]))
  have hrow := fun k hk => hamb_row_of_check hC hon ht hs hpow hplt (hrows k hk)
  refine ⟨hSl, fun k hk => (hrow k hk).1, fun k hk m hm => (hrow k hk).2.1 m hm, fun k hk m hm => ?_⟩
  rw [hVal_scale, show (nc - 1) * t * s + (k + 1) = (nc - 1) * t * s + (k + 1) from rfl]
  exact (hrow k hk).2.2 m hm

/-! ## The table `tbl ++ S` -/

theorem getD_append_left' {α : Type} {a b : List α} {i : Nat} {d : α} (h : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} {a b : List α} {i : Nat} {d : α} (h : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem combAt_append_left {a b : List (List (Nat × Nat))} {j : Nat} (hj : j < a.length) (m : Nat) :
    combAt (a ++ b) j m = combAt a j m := by
  rw [combAt, combAt, getD_append_left' hj]

theorem combAt_append_right {a b : List (List (Nat × Nat))} {j : Nat} (hj : a.length ≤ j) (m : Nat) :
    combAt (a ++ b) j m = combAt b (j - a.length) m := by
  rw [combAt, combAt, getD_append_right' hj]

/-- Comb `c`'s signed point is its row's entry in `tbl ++ S`. -/
theorem hDig_ptF {C : Curve} {P : Point C} {J t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P J t s tbl) (ht : 1 ≤ t) {c : Nat} (hc : c < J) (B i : Nat) :
    zmul (hDig B t s c i) P = if hTop B t s c i then ptN C (combAt (tbl ++ S) c (hIdx B t s c i))
      else negPt (ptN C (combAt (tbl ++ S) c (hIdx B t s c i))) := by
  rw [combAt_append_left (by rw [hT.len]; exact hc), hDig_pt hT ht hc]

/-- Round `i`'s top digit, `2^i` times, is the entry of row `J - 1 + i` of
`tbl ++ S`. -/
theorem hDig_topF {C : Curve} {P : Point C} {J t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P J t s tbl) (hS : HambS C P J t s S) (ht : 1 ≤ t) (hJ : 1 ≤ J) {i : Nat} (hi : i < s)
    (B : Nat) :
    zmul (2 ^ i * hDig B t s (J - 1) i) P =
      if hTop B t s (J - 1) i then ptN C (combAt (tbl ++ S) (J - 1 + i) (hIdx B t s (J - 1) i))
      else negPt (ptN C (combAt (tbl ++ S) (J - 1 + i) (hIdx B t s (J - 1) i))) := by
  obtain e : zmul (2 ^ i * hVal t s (J - 1) (hIdx B t s (J - 1) i)) P =
      ptN C (combAt (tbl ++ S) (J - 1 + i) (hIdx B t s (J - 1) i)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Int.pow_zero, Int.one_mul, Nat.add_zero, combAt_append_left (by rw [hT.len]; omega_using [hJ])]
      exact hT.entry _ (by omega_using [hJ]) _ (hIdx_lt _ _ _ _ _)
    · rw [combAt_append_right (by rw [hT.len]; omega_using [hJ, hi0]), hT.len,
        show J - 1 + i - J = i - 1 by omega_using [hJ, hi0]]
      have := hS.entry (i - 1) (by omega_using [hi, hi0]) _ (hIdx_lt B t s (J - 1) i)
      rwa [Nat.sub_add_cancel hi0] at this
  rw [hDig_eq ht, ← e]
  cases hTop B t s (J - 1) i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← zmul_neg]; congr 1; grind
  · simp only [↓reduceIte, Int.one_mul]

/-- `HambOk` and `HambS` give `tbl ++ S`'s shape. -/
theorem lenF {C : Curve} {P : Point C} {J t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P J t s tbl) (hS : HambS C P J t s S) :
    (tbl ++ S).length = J + (s - 1) ∧ ∀ j < J + (s - 1), ((tbl ++ S).getD j []).length = 2 ^ (t - 1) := by
  refine ⟨by rw [List.length_append, hT.len, hS.len], fun j hj => ?_⟩
  by_cases h : j < J
  · rw [getD_append_left' (by rw [hT.len]; exact h)]; exact hT.lenH j h
  · rw [getD_append_right' (by rw [hT.len]; omega_using [h]), hT.len]
    exact hS.lenH _ (by omega_using [h, hj])

end VG.Proof.Weierstrass
