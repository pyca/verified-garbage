module

public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.Order
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# Checking the signed comb's tables against the group law

From the checks of chords and tangents without inverses (`Law.chord`,
`Law.tangent`), of a point `P` and certificates:

* the powers `[2^q]P`, `q < N = nc t s` (`hPw`, rows of `t s`), each twice the
  one before, the first `P` and the second `G` (so `2 P = G`);
* `[n]P = O`, by the ladder's `Z` for `n` (`ladRep`, as `Order.lean`);
* comb `c`'s entry `0`, `[2^(cts) (2^((t-1)s) - Σ_{j<t-1} 2^(js))]P`, through
  the partial sums `zs`, from `[2^(cts + (t-1)s)]P` less the powers
  `2^(cts + js)` (chords with their reflections, `negN`);
* entry `m ≥ 1`, entry `m - 2^b` plus `[2^(cts + bs + 1)]P` for `b` the top
  bit of `m` (`hVal_add_pow`),

`hambOk_of_check` gives `HambOk`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- The reflection of an affine point, as numbers. -/
def negN (p : Nat) (q : Nat × Nat) : Nat × Nat := (q.1, (p - q.2) % p)

theorem negPt_ptN {q : Nat × Nat} (hy : q.2 < C.p) : negPt (ptN C q) = ptN C (negN C.p q) := by
  show Point.affine _ (-Fin.ofNat C.p q.2) = Point.affine _ _
  congr 1
  apply Fin.ext
  simp only [Fin.val_neg', Fin.val_ofNat, Nat.mod_eq_of_lt hy, negN]
  rw [Nat.mod_mod]

/-- `[k]P = O`, from the ladder's `Z` for `k`. -/
theorem mul_of_ladRep (hC : Law C) {P : Point C} (hP : onCurve C P = true) {Px Py : Fe C}
    (hPr : Rep C Px Py 1 P) {k nb : Nat} (hk : k < 2 ^ nb) (hz : (ladRep C Px Py 1 k nb nb).2.2 = 0) :
    mul k P = .infinity := by
  have h := ladRep_rep hC hP hPr hk nb (Nat.le_refl _)
  rw [Nat.sub_self, Nat.shiftRight_zero] at h
  exact (h.z_eq_zero_iff).mp hz

/-- Power `q` of the rows of `L` powers. -/
def hPw (pw : List (List (Nat × Nat))) (L q : Nat) : Nat × Nat := (pw.getD (q / L) []).getD (q % L) (0, 0)

/-- The checks of the comb's tables `tbl` of `nc` combs of `t` teeth, `s`
rounds, for `P = gh`, with the powers `pw` (rows of `t s`), the partial sums
`zs` and `n < 2^nb`. -/
def hambChecks (C : Curve) (nc t s nb : Nat) (gh : Nat × Nat) (pw zs tbl : List (List (Nat × Nat))) : Bool :=
  let L := t * s
  let N := nc * L
  let lt := fun (q : Nat × Nat) => decide (q.1 < C.p) && decide (q.2 < C.p)
  lt gh && onCurve C (ptN C gh) && decide (C.n < 2 ^ nb) &&
  (ladRep C (Fin.ofNat C.p gh.1) (Fin.ofNat C.p gh.2) 1 C.n nb nb).2.2 == 0 &&
  decide (2 ≤ t) && decide (1 ≤ s) && decide (1 ≤ nc) &&
  hPw pw L 0 == gh && hPw pw L 1 == (C.gx, C.gy) &&
  (List.range N).all (fun q => lt (hPw pw L q)) &&
  (List.range (N - 1)).all (fun q => tangentOk C.p C.a (hPw pw L q).1 (hPw pw L q).2
    (hPw pw L (q + 1)).1 (hPw pw L (q + 1)).2) &&
  tbl.length == nc &&
  (List.range nc).all fun c =>
    let row := tbl.getD c []
    let z := zs.getD c []
    let q0 := c * t * s
    row.length == 2 ^ (t - 1) && row.all lt && z.length == t && z.all lt &&
    z.getD 0 (0, 0) == hPw pw L (q0 + (t - 1) * s) &&
    (List.range (t - 1)).all (fun j => chordOk C.p (z.getD j (0, 0)).1 (z.getD j (0, 0)).2
      (negN C.p (hPw pw L (q0 + j * s))).1 (negN C.p (hPw pw L (q0 + j * s))).2
      (z.getD (j + 1) (0, 0)).1 (z.getD (j + 1) (0, 0)).2) &&
    z.getD (t - 1) (0, 0) == row.getD 0 (0, 0) &&
    (List.range (2 ^ (t - 1) - 1)).all fun m' =>
      chordOk C.p (row.getD (m' + 1 - 2 ^ (m' + 1).log2) (0, 0)).1 (row.getD (m' + 1 - 2 ^ (m' + 1).log2) (0, 0)).2
        (hPw pw L (q0 + (m' + 1).log2 * s + 1)).1 (hPw pw L (q0 + (m' + 1).log2 * s + 1)).2
        (row.getD (m' + 1) (0, 0)).1 (row.getD (m' + 1) (0, 0)).2

/-! ## The values -/

theorem hSv_zero (s : Nat) : ∀ k, hSv s 0 k = -isum (fun j => 2 ^ (j * s)) k
  | 0 => rfl
  | k + 1 => by
    rw [isum_succ', hSv, hSv_zero s k]
    have e : isum (fun x => (2 : Int) ^ ((x + 1) * s)) k = 2 ^ s * isum (fun j => 2 ^ (j * s)) k := by
      rw [← isum_mul_left]; exact isum_congr fun x _ => by rw [Nat.succ_mul, Nat.add_comm, Int.pow_add]
    rw [e, show ((0 % 2 : Nat) : Int) = 0 from rfl, Nat.zero_mul, Int.pow_zero, Int.mul_neg]
    omega_using []

/-- Setting bit `b` (clear in `x < 2^b`) adds `2 · 2^(bs)`. -/
theorem hSv_add_pow (s : Nat) : ∀ b k x, b < k → x < 2 ^ b → hSv s (x + 2 ^ b) k = hSv s x k + 2 * 2 ^ (b * s)
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, x, _, hx => by
    have : x = 0 := by omega_using [hx]
    subst this
    rw [show (0 + 2 ^ 0 : Nat) = 1 from rfl]
    simp only [hSv]
    rw [show (1 : Nat) % 2 = 1 from rfl, show (1 : Nat) / 2 = 0 from rfl, show (0 : Nat) % 2 = 0 from rfl,
      Nat.zero_mul, Int.pow_zero]
    omega_using []
  | b + 1, k + 1, x, hb, hx => by
    have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [hSv]
    have e1 : (x + 2 ^ (b + 1)) % 2 = x % 2 := by omega_using [hp]
    have e2 : (x + 2 ^ (b + 1)) / 2 = x / 2 + 2 ^ b := by omega_using [hp]
    rw [e1, e2, hSv_add_pow s b k (x / 2) (by omega_using [hb]) (by omega_using [hx, hp])]
    rw [show (b + 1) * s = s + b * s by rw [Nat.succ_mul, Nat.add_comm], Int.pow_add]
    grind

theorem hVal_zero (t s c : Nat) : hVal t s c 0 =
    2 ^ (c * t * s + (t - 1) * s) - isum (fun j => 2 ^ (c * t * s + j * s)) (t - 1) := by
  rw [hVal, hSv_zero, Int.pow_add, Int.mul_add, Int.mul_neg, ← isum_mul_left]
  rw [isum_congr (g := fun j => (2 : Int) ^ (c * t * s + j * s)) fun j _ => by rw [Int.pow_add]]
  omega_using []

theorem hVal_add_pow {t s c b x : Nat} (hb : b < t - 1) (hx : x < 2 ^ b) :
    hVal t s c (x + 2 ^ b) = hVal t s c x + 2 ^ (c * t * s + b * s + 1) := by
  rw [hVal, hVal, hSv_add_pow s b (t - 1) x hb hx, Int.pow_succ, Int.pow_add]
  grind

/-! ## Soundness -/

theorem getD_mem' {α : Type} {l : List α} {j : Nat} {d : α} (h : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem _

theorem zmul_one (P : Point C) : zmul 1 P = P := by
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, zmul_natCast, mul_one_pt]

/-- The checks give the tables' shape: `nc` tables of `2^(t-1)` entries. -/
theorem hamb_shape_of_check {nc t s nb : Nat} {gh : Nat × Nat} {pw zs tbl : List (List (Nat × Nat))}
    (h : hambChecks C nc t s nb gh pw zs tbl = true) :
    tbl.length = nc ∧ ∀ c < nc, (tbl.getD c []).length = 2 ^ (t - 1) := by
  simp only [hambChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlen, hcombs⟩ := h
  exact ⟨hlen, fun c hc => (hcombs c hc).1⟩

/-- The checks give the facts the signed comb needs of its tables. -/
theorem hambOk_of_check (hC : Law C) {nc t s nb : Nat} {gh : Nat × Nat} {pw zs tbl : List (List (Nat × Nat))}
    (h : hambChecks C nc t s nb gh pw zs tbl = true) : HambOk C (ptN C gh) nc t s tbl := by
  simp only [hambChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hg1, hg2, hon, hnb, hlad, ht, hs, hnc, hp0, hp1, hplt, htan, hlen, hcombs⟩ := h
  have hN : 2 ≤ nc * (t * s) := by
    have : 2 ≤ t * s := Nat.le_trans ht (Nat.le_mul_of_pos_right t hs)
    exact Nat.le_trans this (Nat.le_mul_of_pos_left _ hnc)
  -- The powers.
  have hpow : ∀ q < nc * (t * s), zmul ((2 : Int) ^ q) (ptN C gh) = ptN C (hPw pw (t * s) q) := by
    intro q
    induction q with
    | zero => intro _; rw [Int.pow_zero, zmul_one, hp0]
    | succ q ih =>
      intro hq
      have := ih (by omega_using [hq])
      rw [Int.pow_succ, Int.mul_comm, Int.two_mul, ← hC.add_zmul hon, this]
      exact hC.tangent (hplt _ hq).1 (htan q (by omega_using [hq]))
  have hplt' : ∀ q < nc * (t * s), (hPw pw (t * s) q).1 < C.p ∧ (hPw pw (t * s) q).2 < C.p := hplt
  refine ⟨hlen, fun c hc => (hcombs c hc).1, fun c hc m hm => ?_, ?_, hon, ?_, ?_⟩
  · exact (hcombs c hc).2.1 _ (getD_mem' (l := tbl.getD c []) (d := (0, 0)) (by
      rw [(hcombs c hc).1]; exact hm))
  · -- The entries.
    intro c hc
    obtain ⟨hrl, hrlt, hzl, hzlt, hz0, hzc, hzt, hent⟩ := hcombs c hc
    have hq : ∀ j < t, c * t * s + j * s < nc * (t * s) := by
      intro j hj
      have h1 : c * t * s + j * s < (c + 1) * t * s := by
        rw [Nat.succ_mul, Nat.add_mul]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj hs) _
      have h2 : (c + 1) * t * s ≤ nc * (t * s) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hc
      omega_using [h1, h2]
    have hzlt' : ∀ j < t, (zs.getD c [] |>.getD j (0, 0)).1 < C.p ∧ (zs.getD c [] |>.getD j (0, 0)).2 < C.p :=
      fun j hj => hzlt _ (getD_mem' (by rw [hzl]; exact hj))
    have hrlt' : ∀ m < 2 ^ (t - 1), (combAt tbl c m).1 < C.p ∧ (combAt tbl c m).2 < C.p :=
      fun m hm => hrlt _ (getD_mem' (by rw [hrl]; exact hm))
    -- The partial sums.
    have hz : ∀ j < t, zmul (2 ^ (c * t * s + (t - 1) * s) - isum (fun j => 2 ^ (c * t * s + j * s)) j)
        (ptN C gh) = ptN C (zs.getD c [] |>.getD j (0, 0)) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [isum, Int.sub_zero, hpow _ (hq _ (by omega_using [ht])), hz0]
      | succ j ih =>
        intro hj
        rw [isum, show ∀ a b c : Int, a - (b + c) = a - b + -c from fun a b c => by omega_using [], ← hC.add_zmul hon, ih (by omega_using [hj]),
          zmul_neg, hpow _ (hq _ (by omega_using [hj])),
          negPt_ptN (hplt' _ (hq _ (by omega_using [hj]))).2]
        have hpl := hplt' _ (hq j (by omega_using [hj]))
        exact hC.chord (hzlt' j (by omega_using [hj])).1 hpl.1 (hzlt' j (by omega_using [hj])).2
          (hzlt' (j + 1) hj).1 (hzc j (by omega_using [hj]))
    have h0 : zmul (hVal t s c 0) (ptN C gh) = ptN C (combAt tbl c 0) := by
      rw [hVal_zero, hz (t - 1) (by omega_using [ht])]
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
        rw [em, hVal_add_pow hbt hx, ← hC.add_zmul hon, ih _ hm' (by omega_using [hm', hm]),
          hpow _ (by
            have := hq (m.log2 + 1) (by omega_using [hbt])
            rw [Nat.succ_mul] at this; omega_using [this, hs])]
        have hc := hent (m - 1) (by omega_using [h, hm])
        rw [Nat.sub_add_cancel h] at hc
        rw [← em]
        have hpl := hplt' (c * t * s + m.log2 * s + 1) (by
            have := hq (m.log2 + 1) (by omega_using [hbt])
            rw [Nat.succ_mul] at this; omega_using [this, hs])
        exact hC.chord (hrlt' _ (by omega_using [hm', hm])).1 hpl.1 (hrlt' _ (by omega_using [hm', hm])).2
          (hrlt' m hm).1 hc
  · -- `2 P = G`.
    have := hpow 1 (by omega_using [hN])
    rw [Int.pow_one, show (2 : Int) = 1 + 1 from rfl, ← hC.add_zmul hon, zmul_one, hp1] at this
    exact this
  · -- `[n]P = O`.
    exact mul_of_ladRep hC hon (rep_affine' hC _ _) hnb hlad

end VG.Proof.Weierstrass
