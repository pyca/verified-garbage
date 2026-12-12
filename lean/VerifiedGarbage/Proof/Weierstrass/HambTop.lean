module

public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS

/-!
# A signed comb of full combs and a narrower top comb

#7307's two-round comb of per-comb teeth (`HambShort`), for the teeth
`tsTop nf w t`: `nf` full combs of `w` teeth and a top comb of `t`. Its full
combs are the uniform comb's (`gDig_full`: `gDig` of comb `c` is `hDig`), so
a round's digits from comb `j` on are the uniform comb's from `j` on and the
top comb's (`gPart_tsTop`). The top comb's digit is `2^(2b)` times the digit of
a comb at `0` of the bits from `2b` on (`gDig_top`), whose row is a uniform
comb's row `0` over `[2^(2b)]P` (`HRowsTop`, `zmul_mul`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- `nf` full combs of `w` teeth, then a top comb of `t`. -/
def tsTop (nf w t : Nat) : List Nat := List.replicate nf w ++ [t]

theorem tsTop_length (nf w t : Nat) : (tsTop nf w t).length = nf + 1 := by simp [tsTop]

theorem tsTop_getD_full {nf w t c : Nat} (hc : c < nf) : (tsTop nf w t).getD c 0 = w := by
  simp [tsTop, List.getD_eq_getElem?_getD, List.getElem?_append, hc]

theorem tsTop_getD_top (nf w t : Nat) : (tsTop nf w t).getD nf 0 = t := by
  simp [tsTop, List.getD_eq_getElem?_getD]

theorem sum_replicate_nat (n w : Nat) : (List.replicate n w).sum = n * w := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem tsTop_sum (nf w t : Nat) : (tsTop nf w t).sum = nf * w + t := by
  simp [tsTop]

theorem gStart_tsTop {nf w t c : Nat} (hc : c ≤ nf) : gStart (tsTop nf w t) c = c * w := by
  unfold gStart tsTop
  rw [List.take_append_of_le_length (by simpa using hc), List.take_replicate, Nat.min_eq_left hc,
    sum_replicate_nat]

/-- A full comb's digit is the uniform comb's. -/
theorem gDig_full (B w c i : Nat) : gDig B (c * w) w i = hDig B w 2 c i := rfl

/-- Round `i`'s digits from comb `j ≤ nf` on: the uniform comb's from `j` on, and the top comb's. -/
theorem gPart_tsTop (B nf w t : Nat) {i j : Nat} (hj : j ≤ nf) :
    gPart B (tsTop nf w t) i j = hPartT B w 2 nf i j + gDig B (nf * w) t i := by
  unfold gPart hPartT
  rw [tsTop_length, show nf + 1 - j = (nf - j) + 1 by omega, isum]
  congr 1
  · refine isum_congr fun x hx => ?_
    rw [gStart_tsTop (by omega), tsTop_getD_full (by omega), gDig_full]
  · rw [show j + (nf - j) = nf by omega, gStart_tsTop (Nat.le_refl _), tsTop_getD_top]

/-- The top comb's digit: `2^(2b)` times the digit of comb `0` of the bits from `2b` on. -/
theorem gDig_top (B b t i : Nat) : gDig B b t i = 2 ^ (2 * b) * hDig (B / 2 ^ (2 * b)) t 2 0 i := by
  unfold gDig hDig
  rw [← isum_mul_left]
  refine isum_congr fun j _ => ?_
  simp only [Nat.zero_mul, Nat.zero_add, hEps, Nat.testBit_div_two_pow]
  rw [show j * 2 + i + 2 * b = (b + j) * 2 + i by omega,
    show (b + j) * 2 = 2 * b + j * 2 by omega, Int.pow_add]
  split <;> grind

/-- `[a]([b]P) = [a b]P`. -/
theorem Law.zmul_mul (hC : Law C) {P : Point C} (hP : onCurve C P = true) (a b : Int) :
    zmul a (zmul b P) = zmul (a * b) P := by
  obtain ⟨A, _, f, hf⟩ := hC.group
  apply hf.inj (hC.onCurve_zmul (hC.onCurve_zmul hP b) a) (hC.onCurve_zmul hP _)
  rw [hC.group_zmul hf (hC.onCurve_zmul hP b), hC.group_zmul hf hP, hC.group_zmul hf hP,
    Lean.Grind.IntModule.mul_zsmul]

/-- A table's rows of `2^(t - 1)` entries `[hVal t s c m]P`: what the selection
and the digit need of `HambOk` (not `P`'s order, nor `2 P = G`), so that a
comb's rows may be over another point (a top comb's, `[2^q]P`). -/
structure HRows (C : Curve) (P : Point C) (nc t s : Nat) (tbl : List (List (Nat × Nat))) : Prop where
  len : tbl.length = nc
  lenH : ∀ c < nc, (tbl.getD c []).length = 2 ^ (t - 1)
  entry : ∀ c < nc, ∀ m < 2 ^ (t - 1), zmul (hVal t s c m) P = ptN C (combAt tbl c m)

theorem hRows_of_hamb {P : Point C} {nc t s : Nat} {tbl : List (List (Nat × Nat))}
    (h : HambOk C P nc t s tbl) : HRows C P nc t s tbl := ⟨h.len, h.lenH, h.entry⟩

theorem hDig_ptR {P : Point C} {nc t s : Nat} {tbl : List (List (Nat × Nat))} (hT : HRows C P nc t s tbl)
    (ht : 1 ≤ t) {c : Nat} (hc : c < nc) (B i : Nat) :
    zmul (hDig B t s c i) P = if hTop B t s c i then ptN C (combAt tbl c (hIdx B t s c i))
      else negPt (ptN C (combAt tbl c (hIdx B t s c i))) := by
  rw [hDig_eq ht, ← hT.entry c hc _ (hIdx_lt B t s c i)]
  cases hTop B t s c i
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]; exact zmul_neg P _
  · simp only [↓reduceIte, Int.one_mul]


/-- The full rows of `GRows` for `tsTop`'s combs (`spec` row `c < nf` at `(c w, w)`): the
uniform comb's tables (`HambOk`) of their `nf` rows. -/
theorem hambOk_of_gRows {P : Point C} {spec : List (Nat × Nat)} {rows : List (List (Nat × Nat))}
    (hR : GRows C P spec rows) {nf w : Nat} (hnf : nf < spec.length)
    (hspec : ∀ c < nf, spec.getD c (0, 0) = (c * w, w)) :
    HambOk C P nf w 2 (rows.take nf) := by
  have hcomb : ∀ c < nf, ∀ m, combAt (rows.take nf) c m = combAt rows c m := fun c hc m => by
    simp only [combAt, List.getD_eq_getElem?_getD, List.getElem?_take, hc, ↓reduceIte]
  refine ⟨?_, fun c hc => ?_, fun c hc m hm => ?_, fun c hc m hm => ?_, hR.onP, hR.dbl, hR.ord⟩
  · rw [List.length_take, hR.len, Nat.min_eq_left (Nat.le_of_lt hnf)]
  · have := hR.lenR c (Nat.lt_trans hc hnf)
    rw [hspec c hc] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hc] using this
  · have := hR.lt c (Nat.lt_trans hc hnf)
    rw [hspec c hc] at this
    rw [hcomb c hc]; exact this m hm
  · have := hR.entry c (Nat.lt_trans hc hnf)
    rw [hspec c hc] at this
    rw [hcomb c hc, ← this m hm]
    rfl

/-- The top row of `GRows` (`spec` row `nf` at `(b, t)`), alone: rows of a uniform comb
over `[2^(2b)]P` (`HRows`). -/
theorem hRows_top (hC : Law C) {P : Point C} {spec : List (Nat × Nat)} {rows : List (List (Nat × Nat))}
    (hR : GRows C P spec rows) {nf b t : Nat} (hnf : nf < spec.length)
    (hspec : spec.getD nf (0, 0) = (b, t)) :
    HRows C (zmul (2 ^ (2 * b)) P) 1 t 2 [rows.getD nf []] := by
  refine ⟨rfl, fun c hc => ?_, fun c hc m hm => ?_⟩
  · obtain rfl : c = 0 := by omega
    have := hR.lenR nf hnf
    rw [hspec] at this
    exact this
  · obtain rfl : c = 0 := by omega
    have := hR.entry nf hnf
    rw [hspec] at this
    rw [hC.zmul_mul hR.onP]
    change zmul _ P = ptN C (combAt rows nf m)
    rw [← this m hm]
    unfold hVal hValQ
    congr 1
    simp only [Nat.zero_mul, Int.pow_zero, Int.one_mul]
    rw [Int.mul_comm, show b * 2 = 2 * b by omega]

end VG.Proof.Weierstrass
