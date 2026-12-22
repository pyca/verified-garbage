module

public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
public import VerifiedGarbage.Proof.Framework.IsPrime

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

/-- The top comb's digit of round `i`: of the bits `B'` from its first, over `[2^q]P`. -/
def hTopD (B' t st q i : Nat) : Int := hDig B' t st 0 i * 2 ^ q

/-- The rounds from `r` on, with a top comb, by Horner's rule: `Σ_{r≤i<st} 2^(i-r) (hRound i + top i)`. -/
def hHiT (B B' w t st nf q r : Nat) : Int :=
  isum (fun x => 2 ^ x * (hRound B w st nf (r + x) + hTopD B' t st q (r + x))) (st - r)

theorem hHiT_top (B B' w t st nf q : Nat) : hHiT B B' w t st nf q st = 0 := by simp [hHiT, isum]

theorem hHiT_step {B B' w t st nf q r : Nat} (hr : r < st) :
    hHiT B B' w t st nf q r = hRound B w st nf r + hTopD B' t st q r + 2 * hHiT B B' w t st nf q (r + 1) := by
  unfold hHiT
  rw [show st - r = (st - (r + 1)) + 1 by omega, isum_succ', ← isum_mul_left]
  simp only [Nat.add_zero, Int.pow_zero, Int.one_mul]
  congr 1
  refine isum_congr fun x _ => ?_
  rw [show r + (x + 1) = r + 1 + x by omega, Int.pow_succ]
  grind

/-- The sums of the comb with a top comb never meet a multiple of `n` where `g` holds:
before the top comb's addition of each round but the first (after the doubling), and
before the addition of full comb `j - 1` of each round. -/
def HSafeT (C : Curve) (B B' w t st nf q : Nat) (g : Prop) : Prop :=
  g → (∀ i, i + 1 < st → ¬ (C.n : Int) ∣ 2 * hHiT B B' w t st nf q (i + 1) ∧
      ¬ (C.n : Int) ∣ (2 * hHiT B B' w t st nf q (i + 1) - hTopD B' t st q i)) ∧
    (∀ i < st, ∀ j, 1 ≤ j → j ≤ nf →
      ¬ (C.n : Int) ∣ (2 * hHiT B B' w t st nf q (i + 1) + hTopD B' t st q i + hPartT B w st nf i j) ∧
      ¬ (C.n : Int) ∣ (2 * hHiT B B' w t st nf q (i + 1) + hTopD B' t st q i + hPartT B w st nf i j -
        hDig B w st (j - 1) i))


/-! ## Two rounds of `tsTop`: the total and the additions' safety -/

section
variable (B nf w t : Nat)

/-- The top comb's digit, of the bits from `2b` (`b = nf w`) over `[2^(2b)]P`, is `HambShort`'s. -/
theorem hTopD_eq (i : Nat) :
    hTopD (B / 2 ^ (2 * (nf * w))) t 2 (2 * (nf * w)) i = gDig B (nf * w) t i := by
  rw [hTopD, gDig_top, Int.mul_comm]

/-- A round: the uniform comb's full combs and the top comb's digit, `HambShort`'s round of `tsTop`. -/
theorem round_tsTop (i : Nat) :
    hRound B w 2 nf i + hTopD (B / 2 ^ (2 * (nf * w))) t 2 (2 * (nf * w)) i = gPart B (tsTop nf w t) i 0 := by
  rw [gPart_tsTop B nf w t (Nat.zero_le _), hPartT_zero, hTopD_eq]

theorem hHiT_one_tsTop :
    hHiT B (B / 2 ^ (2 * (nf * w))) w t 2 nf (2 * (nf * w)) 1 = gPart B (tsTop nf w t) 1 0 := by
  simp only [hHiT, Nat.reduceSub, isum, Int.pow_zero, Int.one_mul, Int.zero_add, Nat.add_zero, round_tsTop]

/-- Both rounds: `2 (B mod 2^N) + 1 - 2^N` for `N = 2 (nf w + t)`, the bits the comb reads. -/
theorem hHiT_zero_tsTop :
    hHiT B (B / 2 ^ (2 * (nf * w))) w t 2 nf (2 * (nf * w)) 0 =
      2 * ((B % 2 ^ (2 * (nf * w + t)) : Nat) : Int) + 1 - 2 ^ (2 * (nf * w + t)) := by
  have h := gTotal (B := B) (ts0 := tsTop nf w t) (ts1 := tsTop nf w t) (Or.inl rfl)
  rw [tsTop_sum, show nf * w + t + (nf * w + t) = 2 * (nf * w + t) by omega] at h
  rw [← h]
  simp only [hHiT, Nat.sub_zero, isum, Int.pow_zero, Int.one_mul, Int.zero_add, Nat.zero_add, Int.pow_one,
    round_tsTop]
  omega

end

/-- The additions of the comb of `tsTop` never meet a multiple of `n` but perhaps the last, comb
`0`'s of round `0` (`HambShort`'s `gamb_r1` and `gamb_r0`, for `2^N < 2 n`): `HSafeT` where `g`
also says the last does not. -/
theorem hsafeT_tsTop {nf w t : Nat} (hw : 1 ≤ w) (ht : 1 ≤ t) (hnf : 1 ≤ nf)
    (hn : 2 ^ (2 * (nf * w + t)) < 2 * C.n) (hodd : C.n % 2 = 1) (B : Nat) {g : Prop}
    (hlast : g → ¬ (C.n : Int) ∣ (2 * gPart B (tsTop nf w t) 1 0 + gPart B (tsTop nf w t) 0 1 - hDig B w 2 0 0)) :
    HSafeT C B (B / 2 ^ (2 * (nf * w))) w t 2 nf (2 * (nf * w)) g := by
  have hT : TeethOk (tsTop nf w t) := fun c hc => by
    rw [tsTop_length] at hc
    rcases Nat.lt_or_ge c nf with h | h
    · rw [tsTop_getD_full h]; exact hw
    · rw [show c = nf by omega, tsTop_getD_top]; exact ht
  have hN : 2 ^ ((tsTop nf w t).sum + (tsTop nf w t).sum) < 2 * C.n := by
    rw [tsTop_sum, show nf * w + t + (nf * w + t) = 2 * (nf * w + t) by omega]; exact hn
  have hlen := tsTop_length nf w t
  intro hg
  refine ⟨fun i hi => ?_, fun i hi j hj1 hjn => ?_⟩
  · obtain rfl : i = 0 := by omega
    obtain ⟨h1, h2⟩ := gamb_r0 (B := B) hT hT (by rw [hlen]; omega) (Or.inl rfl) hN hodd
      (j := nf + 1) (by omega) (by rw [hlen]; exact Nat.le_refl _)
    rw [hHiT_one_tsTop]
    have e0 : gPart B (tsTop nf w t) 0 (nf + 1) = 0 := by simp [gPart, hlen, isum]
    rw [e0, Int.add_zero] at h1 h2
    refine ⟨h1, ?_⟩
    have h2' := h2 (by omega)
    rwa [show nf + 1 - 1 = nf by omega, gStart_tsTop (Nat.le_refl _), tsTop_getD_top, ← hTopD_eq] at h2'
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [hHiT_one_tsTop, Int.add_assoc, show hTopD (B / 2 ^ (2 * (nf * w))) t 2 (2 * (nf * w)) 0 +
          hPartT B w 2 nf 0 j = gPart B (tsTop nf w t) 0 j by rw [gPart_tsTop B nf w t hjn, hTopD_eq, Int.add_comm]]
      obtain ⟨h1, h2⟩ := gamb_r0 (B := B) hT hT (by rw [hlen]; omega) (Or.inl rfl) hN hodd
        (j := j) hj1 (by rw [hlen]; omega)
      refine ⟨h1, ?_⟩
      rcases Nat.lt_or_ge 1 j with hj2 | hj2
      · have h2' := h2 hj2
        rwa [gStart_tsTop (by omega), tsTop_getD_full (by omega), gDig_full] at h2'
      · obtain rfl : j = 1 := by omega
        exact hlast hg
    · rw [show (1 + 1 : Nat) = 2 from rfl, hHiT_top, Int.mul_zero, Int.zero_add,
        show hTopD (B / 2 ^ (2 * (nf * w))) t 2 (2 * (nf * w)) 1 + hPartT B w 2 nf 1 j =
          gPart B (tsTop nf w t) 1 j by rw [gPart_tsTop B nf w t hjn, hTopD_eq, Int.add_comm]]
      obtain ⟨h1, h2⟩ := gamb_r1 (B := B) hT (Nat.le_refl _) hN hj1 (by rw [hlen]; omega)
      refine ⟨h1, ?_⟩
      rwa [gStart_tsTop (by omega), tsTop_getD_full (by omega), gDig_full] at h2

/-! ## The comb of `tsTop` for the bits of `k + c₀` -/

/-- `n ∣ x` from `n ∣ 2 x`, for odd `n`. -/
private theorem dvd_of_dvd_two_odd {n : Nat} (hodd : n % 2 = 1) {x : Int} (h : (n : Int) ∣ 2 * x) :
    (n : Int) ∣ x := by
  have e : x = ((n + 1) / 2 : Nat) * (2 * x) - (n : Int) * x := by
    have : (((n + 1) / 2 : Nat) : Int) * 2 = (n : Int) + 1 := by omega
    rw [← Int.mul_assoc, this, Int.add_mul, Int.one_mul]; omega
  rw [e]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

/-- `2 (B mod 2^N) + 1 - 2^N = 2 k - n` for `B = k + c₀`, `c₀ = (2^N - 1 - n) / 2`, `k < n ≤ 2^N`,
`n` odd, `1 ≤ N`. -/
theorem total_k {N n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ N) (hodd : n % 2 = 1) (hN1 : 1 ≤ N) :
    2 * (((k + (2 ^ N - 1 - n) / 2) % 2 ^ N : Nat) : Int) + 1 - 2 ^ N = 2 * (k : Int) - n := by
  rw [show (2 : Int) ^ N = ((2 ^ N : Nat) : Int) from (Int.natCast_pow 2 _).symm]
  have hev : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  generalize 2 ^ (N - 1) = X at hev
  generalize 2 ^ N = M at hN hev ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  have e0 : 2 * (k + (M - 1 - n) / 2) + 1 + n = 2 * k + M := by omega
  omega

/-- The comb of `tsTop nf w t` over the bits of `B = k + c₀` (`N = 2 (nf w + t)`, `k < n ≤ 2^N < 2 n`):
safe (`HSafeT`) where `n ∤ k - d` for its last digit `d`, and both rounds give `2 k - n`. -/
theorem hsafeT_tsTop_k {nf w t k : Nat} (hw : 1 ≤ w) (ht : 1 ≤ t) (hnf : 1 ≤ nf)
    (hn : 2 ^ (2 * (nf * w + t)) < 2 * C.n) (hN : C.n ≤ 2 ^ (2 * (nf * w + t))) (hodd : C.n % 2 = 1)
    (hk : k < C.n) :
    HSafeT C (k + (2 ^ (2 * (nf * w + t)) - 1 - C.n) / 2)
        ((k + (2 ^ (2 * (nf * w + t)) - 1 - C.n) / 2) / 2 ^ (2 * (nf * w))) w t 2 nf (2 * (nf * w))
        (¬ (C.n : Int) ∣ ((k : Int) - hDig (k + (2 ^ (2 * (nf * w + t)) - 1 - C.n) / 2) w 2 0 0)) ∧
      hHiT (k + (2 ^ (2 * (nf * w + t)) - 1 - C.n) / 2)
        ((k + (2 ^ (2 * (nf * w + t)) - 1 - C.n) / 2) / 2 ^ (2 * (nf * w))) w t 2 nf (2 * (nf * w)) 0 =
        2 * (k : Int) - C.n := by
  generalize hB : k + (2 ^ (2 * (nf * w + t)) - 1 - C.n) / 2 = B
  have hT : 2 * ((B % 2 ^ (2 * (nf * w + t)) : Nat) : Int) + 1 - 2 ^ (2 * (nf * w + t)) = 2 * (k : Int) - C.n := by
    rw [← hB]; exact total_k hk hN hodd (by omega)
  refine ⟨hsafeT_tsTop hw ht hnf hn hodd B fun hg hd => hg ?_, by rw [hHiT_zero_tsTop, hT]⟩
  have h := gTotal (B := B) (ts0 := tsTop nf w t) (ts1 := tsTop nf w t) (Or.inl rfl)
  rw [tsTop_sum, show nf * w + t + (nf * w + t) = 2 * (nf * w + t) by omega, hT] at h
  have hs := gPart_step (B := B) (ts := tsTop nf w t) (i := 0) (j := 1) (Nat.le_refl _)
    (by rw [tsTop_length]; omega)
  have hd0 := gDig_full B w 0 0
  rw [Nat.zero_mul] at hd0
  rw [Nat.sub_self, gStart_zero, tsTop_getD_full hnf, hd0] at hs
  obtain ⟨m, hm⟩ := hd
  refine dvd_of_dvd_two_odd hodd ⟨m + 1, ?_⟩
  rw [Int.mul_add, Int.mul_one]
  omega

/-- The bits of `B` that a comb of `6` teeth in `2` rounds reads for its first digit, in their
places: `Nat` arithmetic, which the kernel runs natively. -/
def dig62 (B : Nat) : Nat :=
  B % 2 + 4 * (B / 4 % 2) + 16 * (B / 16 % 2) + 64 * (B / 64 % 2) + 256 * (B / 256 % 2) + 1024 * (B / 1024 % 2)

theorem hDig62_eq (B : Nat) : hDig B 6 2 0 0 = 2 * (dig62 B : Int) - 1365 := by
  have e (p : Nat) : hEps B p = 2 * ((B / 2 ^ p % 2 : Nat) : Int) - 1 := by
    rw [hEps, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (B / 2 ^ p) with h | h <;> simp [h]
  simp only [hDig, isum, e, dig62, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.div_one, Int.reducePow]
  omega

/-- `p` of every number below `n`: a loop the kernel runs without `Decidable` instances. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec {p : Nat → Bool} : ∀ {n : Nat}, allBelow p n = true → ∀ k < n, p k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact allBelow_spec h.2 k hk
    · exact h.1

/-- The last addition of a comb of `6` teeth in `2` rounds is of distinct points for every
`k < n` (`n ∤ k - d`, `d` its first digit, at most `1365`) where it is for the `k` and `n - k`
below `1366`, which the kernel checks, in `Nat` (`hDig62_eq`). -/
theorem safe62_of_checks {n c0 : Nat} (hn : 2732 < n)
    (hlo : allBelow (fun k => !Nat.beq (2 * dig62 (k + c0)) (k + 1365)) 1366 = true)
    (hhi : allBelow (fun j => !Nat.beq (2 * dig62 (n - (j + 1) + c0) + (j + 1)) 1365) 1365 = true) :
    ∀ k < n, ¬ (n : Int) ∣ ((k : Int) - hDig (k + c0) 6 2 0 0) := by
  replace hlo : ∀ k < 1366, hDig (k + c0) 6 2 0 0 ≠ k := fun k hk h =>
    absurd (allBelow_spec hlo k hk) (by
      rw [hDig62_eq] at h; rw [show 2 * dig62 (k + c0) = k + 1365 by omega, Nat.beq_refl]; decide)
  replace hhi : ∀ j < 1366, 1 ≤ j → hDig (n - j + c0) 6 2 0 0 ≠ -(j : Int) := fun j hj h1 h =>
    absurd (allBelow_spec hhi (j - 1) (by omega)) (by
      rw [hDig62_eq] at h
      rw [show j - 1 + 1 = j by omega, show 2 * dig62 (n - j + c0) + j = 1365 by omega]; decide)
  intro k hk ⟨m, hm⟩
  obtain ⟨b1, b2⟩ := hDig62_le (k + c0)
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 0 with h | h
    · have : (n : Int) * m ≤ -(n : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (Int.natCast_nonneg n); omega
      omega
    · rcases Int.lt_or_le 1 m with h' | h'
      · have : (n : Int) * 2 ≤ (n : Int) * m := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
        omega
      · omega
  rcases hm01 with rfl | rfl
  · exact hlo k (by omega) (by omega)
  · have := hhi (n - k) (by omega) (by omega)
    rw [show n - (n - k) = k by omega] at this
    exact this (by omega)

/-! ## Multiples of the comb's point -/

/-- Integer multiples of `P` agree only for integers congruent modulo `n`: what the comb's
incomplete additions need of its point. -/
def ZDvd (C : Curve) (P : Point C) : Prop := ∀ a b : Int, zmul a P = zmul b P → (C.n : Int) ∣ a - b

theorem cop_of_isPrime {n : Nat} (h : IsPrime n) : ∀ m, 0 < m → m < n → Nat.gcd m n = 1 := by
  intro m h0 h1
  rcases h.2 _ (Nat.gcd_dvd_right m n) with e | e
  · exact e
  · have : n ∣ m := e ▸ Nat.gcd_dvd_left m n
    exact absurd (Nat.le_of_dvd h0 this) (Nat.not_le.mpr h1)

/-- `ZDvd` for a point `P` with `[n]P = O`, `n` prime (`Law.zmul_dvd`'s proof, for `P`). -/
theorem zDvd_of_ord (hC : Law C) {P : Point C} (hP : onCurve C P = true) (hn : mul C.n P = .infinity)
    (hP0 : P ≠ .infinity) (hpr : IsPrime C.n) : ZDvd C P := by
  intro a b h
  have hn0 : 0 < C.n := by have := hpr.1; omega
  obtain ⟨A, _, f, hf⟩ := hC.group
  have hinf : f .infinity = 0 := by
    have := hf.mul hP 0
    rw [show mul 0 P = .infinity by rw [Spec.Weierstrass.mul]; simp,
      Int.natCast_zero, Lean.Grind.IntModule.zero_zsmul] at this
    exact this
  have hng : (C.n : Int) • f P = 0 := by rw [← hf.mul hP, hn, hinf]
  have hab : (a - b) • f P = 0 := by
    have h' := congrArg f h
    rw [hC.group_zmul hf hP, hC.group_zmul hf hP] at h'
    rw [Int.sub_eq_add_neg, Lean.Grind.IntModule.add_zsmul, Lean.Grind.IntModule.neg_zsmul, h']
    grind
  have habs : ((a - b).natAbs : Int) • f P = 0 := by
    rcases Int.natAbs_eq (a - b) with e | e
    · rw [← e]; exact hab
    · have : ((a - b).natAbs : Int) = -(a - b) := by omega
      rw [this, Lean.Grind.IntModule.neg_zsmul, hab]; grind
  rw [← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_natCast]
  refine Classical.byContradiction fun hnd => ?_
  have hm : 0 < (a - b).natAbs % C.n := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hg1 : Nat.gcd ((a - b).natAbs) C.n = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    exact cop_of_isPrime hpr _ hm (Nat.mod_lt _ hn0)
  have h1 := zsmul_gcd_eq_zero (f P) _ _ habs hng
  rw [hg1, Int.natCast_one, Lean.Grind.IntModule.one_zsmul] at h1
  exact hP0 (hf.inj (P := P) (Q := .infinity) hP rfl (h1.trans hinf.symm))

end VG.Proof.Weierstrass
